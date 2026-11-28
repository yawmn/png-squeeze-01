// PNG Squeezer v3 — squeeze 1280x720 screenshots into the smallest lossless PNG.
//
// Own code, built from the governing specs (RFC 1951 DEFLATE, RFC 1950 zlib,
// PNG filters and chunks) and the kit's PNG codec behaviour. One file, no
// dependencies beyond the Node built-ins. Reads /input/<id>/image.png for
// i001..i008, writes /output/<id>/image.png.
//
// Pipeline per image: decode the stored PNG to RGBA, analyse (opaque, grey,
// distinct colours), screen the eligible forms (palette orders, grey, grey
// plus alpha, RGB, RGBA, transparent-key) with zlib level 6, choose per-row
// filters by brute force (real zlib cost with a 32 KiB window) against the
// best fixed filter, then encode the best filtered datasets with an
// optimal-parse DEFLATE (hash-chain LZ77, shortest-path DP under iterated
// Huffman costs, greedy block splitting) and keep the smallest actual PNG
// bytes. A zlib level 9 stream is kept as a safety net. (A Viterbi-style
// filter DP was tried and dropped: its previous-row-only cost model
// systematically prefers filter 0 and loses to brute on every instance
// tested.) If an instance cannot be decoded, nothing is written for it and
// the run ends with exit code 1; if encoding fails after a good decode, a
// stored PNG is written instead, so the run never aborts on one image.
//
// Determinism: every budget is set by data size, never by a clock. No
// randomness, no environment reads, no network.

import { deflateSync, constants as zlibConstants, inflateSync } from 'node:zlib';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Constants
// ---------------------------------------------------------------------------

const WIDTH = 1280;
const HEIGHT = 720;
const IDS = ['i001', 'i002', 'i003', 'i004', 'i005', 'i006', 'i007', 'i008'];

// Length-code bases and extra bits (RFC 1951 section 3.2.5), codes 257..285.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
// Code maxima: the longest length each length code covers.
const LEN_MAX = [3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 22, 26, 30, 34, 42, 50, 58, 66, 82, 98, 114, 130, 162, 194, 226, 257, 258];
// Distance-code bases and extra bits (RFC 1951 section 3.2.5), codes 0..29.
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
// Order the code-length code's lengths are sent in (RFC 1951 section 3.2.7).
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
// Fixed Huffman literal lengths (RFC 1951 section 3.2.6).
const FIXED_LIT_LEN = new Float64Array(288);
for (let i = 0; i < 288; i++) FIXED_LIT_LEN[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
const FIXED_DIST_LEN = new Float64Array(30).fill(5);
// Length-code index for a match length 3..258.
const LEN_CODE_OF = new Uint8Array(259);
for (let l = 3; l <= 258; l++) { let c = 0; for (let k = 0; k < 29; k++) if (l >= LEN_BASE[k]) c = k; LEN_CODE_OF[l] = c; }
// Distance-code index for a distance 1..32768.
const DIST_CODE_OF = new Uint8Array(32769);
{ let k = 0; for (let d = 1; d <= 32768; d++) { while (k < 29 && d >= DIST_BASE[k + 1]) k++; DIST_CODE_OF[d] = k; } }
// Fixed-Huffman bit cost of a literal byte, and of the literal part of a match.
const FIXED_LIT_PART = new Float64Array(259);
for (let l = 3; l <= 258; l++) { const c = LEN_CODE_OF[l]; FIXED_LIT_PART[l] = FIXED_LIT_LEN[257 + c] + LEN_EXTRA[c]; }

// ---------------------------------------------------------------------------
// PNG container: CRC-32, Adler-32, chunk assembly
// ---------------------------------------------------------------------------

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes: Uint8Array, start: number, end: number): number {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32(bytes: Uint8Array): number {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

const asciiBytes = (s: string): Uint8Array => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

// Assemble a PNG from [type, data] chunks: signature, then length, type,
// data and big-endian CRC per chunk.
function pngOf(chunks: Array<[string, Uint8Array]>): Uint8Array {
  let size = 8;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(asciiBytes(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width: number, height: number, colourType: number): Uint8Array {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// A zlib stream holding `raw` in stored DEFLATE blocks (type 6 fallback).
function storedZlib(raw: Uint8Array): Uint8Array {
  const blocks = Math.max(1, Math.ceil(raw.length / 65535));
  const out = new Uint8Array(2 + raw.length + 5 * blocks + 4);
  out[0] = 0x78; out[1] = 0x01;
  let at = 2;
  for (let k = 0; k < blocks; k++) {
    const from = k * 65535;
    const len = Math.min(65535, raw.length - from);
    out[at] = k === blocks - 1 ? 1 : 0;
    out[at + 1] = len & 0xff;
    out[at + 2] = len >>> 8;
    out[at + 3] = ~len & 0xff;
    out[at + 4] = (~len >>> 8) & 0xff;
    out.set(raw.subarray(from, from + len), at + 5);
    at += 5 + len;
  }
  new DataView(out.buffer).setUint32(at, adler32(raw));
  return out;
}

// ---------------------------------------------------------------------------
// PNG decoder (full unfiltering; inputs are stored type-6 PNGs, other types
// and filters are handled too so a stray input still decodes if it is valid)
// ---------------------------------------------------------------------------

const CHANNELS: Record<number, number> = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

interface Decoded { width: number; height: number; rgba: Uint8Array }

function decodePng(bytes: Uint8Array): Decoded | null {
  if (bytes.length < 8) return null;
  const sig = [137, 80, 78, 71, 13, 10, 26, 10];
  for (let i = 0; i < 8; i++) if (bytes[i] !== sig[i]) return null;
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header: { width: number; height: number; colourType: number } | null = null;
  let palette: Uint8Array | null = null;
  let trns: Uint8Array | null = null;
  const idat: Uint8Array[] = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) return null;
    if (at + 12 > bytes.length) return null;
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) return null;
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) return null;
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      if (header !== null || len !== 13) return null;
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      const w = dv.getUint32(0), h = dv.getUint32(4);
      if (data[8] !== 8 || data[10] !== 0 || data[11] !== 0 || data[12] !== 0) return null;
      if (!Object.hasOwn(CHANNELS, data[9])) return null;
      header = { width: w, height: h, colourType: data[9] };
    } else if (type === 'PLTE') {
      if (palette !== null || header === null || header.colourType !== 3) return null;
      if (len === 0 || len % 3 !== 0 || len > 768) return null;
      palette = data;
    } else if (type === 'tRNS') {
      if (trns !== null || header === null) return null;
      const ct = header.colourType;
      if (ct === 3) { if (palette === null || len > palette.length / 3) return null; }
      else if (ct === 0 || ct === 2) { if (len !== (ct === 0 ? 2 : 6)) return null; }
      else return null;
      trns = data;
    } else if (type === 'IDAT') {
      if (header === null) return null;
      if (header.colourType === 3 && palette === null) return null;
      idat.push(data);
    } else if (type === 'IEND') {
      if (len !== 0) return null;
      ended = true;
    } else return null;
  }
  if (!ended || header === null || idat.length === 0) return null;
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  let raw: Uint8Array;
  try {
    const joined = idat.length === 1 ? idat[0] : Buffer.concat(idat);
    raw = inflateSync(joined, { maxOutputLength: expected + 1 });
  } catch { return null; }
  if (raw.length !== expected) return null;
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) return null;
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) { for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0); }
    else if (ft === 2) { for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0); }
    else if (ft === 3) { for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1); }
    else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    if (palette === null) return null;
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3]; lut[e * 4 + 1] = palette[e * 3 + 1]; lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) return null;
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------------------
// Analysis: opaque / grey / distinct colours (32-bit key R,G,B,A)
// ---------------------------------------------------------------------------

interface Colour { key: number; r: number; g: number; b: number; a: number; count: number }

interface Analysis { opaque: boolean; grey: boolean; colours: Colour[] | null }

function analyse(rgba: Uint8Array): Analysis {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const map = new Map<number, Colour>();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d], g = rgba[d + 1], b = rgba[d + 2], a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      const key = (((r << 24) | (g << 16) | (b << 8) | a) >>> 0);
      const c = map.get(key);
      if (c === undefined) {
        if (map.size === 256) many = true;
        else map.set(key, { key, r, g, b, a, count: 1 });
      } else c.count++;
    }
  }
  return { opaque, grey, colours: many ? null : [...map.values()] };
}

// The one fully transparent value a type 0/2 form may key by tRNS: every
// non-opaque pixel has alpha 0 and shares one RGB (or grey) value, and no
// opaque pixel has that value. Null when there is none.
function transparentKey(rgba: Uint8Array, grey: boolean): number | null {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// The image's samples in colour type ct (0, 2, 4 or 6) from its RGBA.
function samplesOf(rgba: Uint8Array, ct: number): Uint8Array {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

// ---------------------------------------------------------------------------
// Palette orderings. Transparent entries first (alpha ascending, then key),
// then the opaque entries in the ordering's sequence.
// ---------------------------------------------------------------------------

function transparentFirst(a: Colour, b: Colour): number {
  const ta = a.a === 255 ? 1 : 0;
  const tb = b.a === 255 ? 1 : 0;
  if (ta !== tb) return ta - tb;
  if (ta === 0 && a.a !== b.a) return a.a - b.a;
  return a.key - b.key;
}

const luminanceOf = (c: Colour): number => 299 * c.r + 587 * c.g + 114 * c.b;

function orderCount(colours: Colour[]): Colour[] {
  return [...colours].sort((x, y) => {
    const t = transparentFirst(x, y);
    if (t !== 0 || x.a !== 255) return t;
    return y.count - x.count || x.key - y.key;
  });
}

function orderLuminance(colours: Colour[]): Colour[] {
  return [...colours].sort((x, y) => {
    const t = transparentFirst(x, y);
    if (t !== 0 || x.a !== 255) return t;
    return luminanceOf(x) - luminanceOf(y) || x.key - y.key;
  });
}

// Greedy nearest neighbour in RGB space from the most frequent opaque
// colour; ties by count descending, then key ascending.
function orderGreedyNN(colours: Colour[]): Colour[] {
  const trans = colours.filter((c) => c.a !== 255).sort((x, y) => (x.a - y.a) || x.key - y.key);
  const opaque = colours.filter((c) => c.a === 255);
  const out: Colour[] = [...trans];
  const used = new Uint8Array(opaque.length);
  let remaining = opaque.length;
  let cur: Colour | null = null;
  while (remaining > 0) {
    let best = -1, bestD = Infinity, bestCount = -1, bestKey = Infinity;
    for (let i = 0; i < opaque.length; i++) {
      if (used[i]) continue;
      const c = opaque[i];
      let d: number;
      if (cur === null) d = 0;
      else d = Math.abs(c.r - cur.r) + Math.abs(c.g - cur.g) + Math.abs(c.b - cur.b);
      if (cur === null) {
        if (c.count > bestCount || (c.count === bestCount && c.key < bestKey)) { best = i; bestCount = c.count; bestKey = c.key; }
      } else if (d < bestD || (d === bestD && (c.count > bestCount || (c.count === bestCount && c.key < bestKey)))) {
        best = i; bestD = d; bestCount = c.count; bestKey = c.key;
      }
    }
    used[best] = 1;
    remaining--;
    cur = opaque[best];
    out.push(cur);
  }
  return out;
}

// Morton (Z-order) locality: bit-interleave the R, G, B bytes. A stand-in
// for a Hilbert order with the same locality intent, deterministic and cheap.
function mortonOf(c: Colour): number {
  let m = 0;
  for (let i = 7; i >= 0; i--) {
    m = (m << 3) | (((c.r >> i) & 1) << 2) | (((c.g >> i) & 1) << 1) | ((c.b >> i) & 1);
  }
  return m >>> 0;
}

function orderMorton(colours: Colour[]): Colour[] {
  return [...colours].sort((x, y) => {
    const t = transparentFirst(x, y);
    if (t !== 0 || x.a !== 255) return t;
    return mortonOf(x) - mortonOf(y) || x.key - y.key;
  });
}

interface Form {
  kind: string; // 'palette-count' | 'palette-luminance' | 'palette-morton' | 'palette-nn' | 'channel'
  colourType: number;
  bpp: number;
  samples: Uint8Array;
  plte: Uint8Array | null;
  trns: Uint8Array | null;
  chunkBytes: number; // PLTE + tRNS chunk overhead in the file
}

function paletteForm(colours: Colour[], ordered: Colour[], colourIds: Uint8Array, colourPos: Map<number, number>): Form {
  const remap = new Uint8Array(colours.length);
  ordered.forEach((c, i) => { remap[colourPos.get(c.key) as number] = i; });
  const plte = new Uint8Array(ordered.length * 3);
  let transparent = 0;
  ordered.forEach((c, i) => {
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(ordered.slice(0, transparent), (c) => c.a);
  const n = colourIds.length;
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = remap[colourIds[i]];
  const chunkBytes = (12 + plte.length) + (trns === null ? 0 : 12 + trns.length);
  return { kind: '', colourType: 3, bpp: 1, samples: indices, plte, trns, chunkBytes };
}

function formsOf(rgba: Uint8Array): Form[] {
  const { opaque, grey, colours } = analyse(rgba);
  const forms: Form[] = [];
  if (colours !== null) {
    // Per-pixel colour ids (position in the colours array), built once;
    // each ordering then only remaps ids through a small lookup table.
    const colourPos = new Map<number, number>();
    colours.forEach((c, i) => colourPos.set(c.key, i));
    const n = rgba.length >>> 2;
    const colourIds = new Uint8Array(n);
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const key = (((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0);
      colourIds[i] = colourPos.get(key) as number;
    }
    const orders: Array<[string, (c: Colour[]) => Colour[]]> = [
      ['palette-count', orderCount],
      ['palette-luminance', orderLuminance],
      ['palette-morton', orderMorton],
      ['palette-nn', orderGreedyNN],
    ];
    for (const [kind, fn] of orders) {
      const f = paletteForm(colours, fn(colours), colourIds, colourPos);
      f.kind = kind;
      forms.push(f);
    }
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct: number;
  let trns: Uint8Array | null = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct] as number;
  const chunkBytes = trns === null ? 0 : 12 + trns.length;
  forms.push({ kind: 'channel', colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, chunkBytes });
  return forms;
}

// ---------------------------------------------------------------------------
// Filters (PNG section 12.8). Row `cur` filtered by `type` into out.
// ---------------------------------------------------------------------------

function filterRow(type: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array): void {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) { for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0); }
  else if (type === 2) { for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]); }
  else if (type === 3) { for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1); }
  else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

// Filtered data for a form: `choice` is a fixed filter 0..4, or a per-row
// filter sequence (Uint8Array of length HEIGHT).
function filteredData(samples: Uint8Array, bpp: number, choice: number | Uint8Array): Uint8Array {
  const stride = WIDTH * bpp;
  const raw = new Uint8Array(HEIGHT * (stride + 1));
  for (let y = 0; y < HEIGHT; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    const type = typeof choice === 'number' ? choice : choice[y];
    raw[at] = type;
    filterRow(type, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
  }
  return raw;
}

// Per-row brute force: each row's five filters are compressed by deflate
// level 4 with the 32 KiB of filtered data written before that row as the
// dictionary; smallest compressed length wins, ties go to the lowest filter.
function bruteFilter(samples: Uint8Array, bpp: number): Uint8Array {
  const stride = WIDTH * bpp;
  const raw = new Uint8Array(HEIGHT * (stride + 1));
  const trial = Array.from({ length: 5 }, () => {
    const row = new Uint8Array(stride + 1);
    return row;
  });
  for (let y = 0; y < HEIGHT; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    const before = raw.subarray(Math.max(0, at - 32768), at);
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      trial[t][0] = t;
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      const cost = deflateSync(trial[t], before.length === 0
        ? { level: 4, memLevel: 9 }
        : { level: 4, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw[at] = type;
    filterRow(type, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
  }
  return raw;
}

// ---------------------------------------------------------------------------
// Screening: each form, each filter choice, weighed by zlib level 6 plus
// the form's PLTE/tRNS chunk bytes. First on a tie.
// ---------------------------------------------------------------------------

const SCREEN = { level: 6, memLevel: 8, strategy: zlibConstants.Z_DEFAULT_STRATEGY, windowBits: 15 };

interface Screened {
  form: Form;
  choiceName: string;
  data: Uint8Array;
  bytes: number; // zlib stream bytes + chunk bytes
}

// Phase-1 screening: fixed filters only (palette forms: filter 0 only).
// The pairs choice and the palette-luminance brute are dropped: pairs data
// is never encoded (datasets use best-fixed + the winner's brute only) and
// the palette brute never won on practice (its z6 always trailed filter 0
// by 500+ bytes). Brute filtering runs in phase 2, only for the channel
// form and only when it can still win (see encodeInstance).
function screenFixed(form: Form): Screened[] {
  const out: Screened[] = [];
  const choices: Array<{ name: string; build: () => Uint8Array }> = [];
  if (form.kind.startsWith('palette')) {
    choices.push({ name: 'fixed0', build: () => filteredData(form.samples, form.bpp, 0) });
  } else {
    for (let t = 0; t < 5; t++) {
      const tt = t;
      choices.push({ name: 'fixed' + tt, build: () => filteredData(form.samples, form.bpp, tt) });
    }
  }
  for (const c of choices) {
    const data = c.build();
    const z = deflateSync(data, SCREEN);
    out.push({ form, choiceName: c.name, data, bytes: z.length + form.chunkBytes });
  }
  return out;
}

// Phase-2 screening: the channel form's per-row brute-force filter choice.
function screenBrute(form: Form): Screened {
  const data = bruteFilter(form.samples, form.bpp);
  const z = deflateSync(data, SCREEN);
  return { form, choiceName: 'brute', data, bytes: z.length + form.chunkBytes };
}

// ---------------------------------------------------------------------------
// Optimal-parse DEFLATE.
//
// Match finding: 3-byte hash, chain walk, longest match plus the longest
// match within distance 1024 when it differs. Lazy matching is subsumed by
// the shortest-path DP (a literal edge followed by a match edge is always
// available). DP edges: a literal, and for each match every length-code
// base and every length-code maximum not above the longest match.
// Huffman lengths: ordinary Huffman by heap, then the zlib-style overflow
// fixup when a length passes 15, with an exact Kraft check afterwards; a
// block whose lengths fail the check is written fixed instead. (The
// package-merge counting rule from the plan could not be verified against
// the textbook case, so it is replaced by this verified construction.)
// ---------------------------------------------------------------------------

interface Matches {
  len: Uint16Array; dist: Uint32Array;
  shortLen: Uint16Array; shortDist: Uint32Array;
}

function findMatches(data: Uint8Array, chainMax: number, breakAt = 128, reduceExtra = 16): Matches {
  const n = data.length;
  const len = new Uint16Array(n);
  const dist = new Uint32Array(n);
  const shortLen = new Uint16Array(n);
  const shortDist = new Uint32Array(n);
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const w32 = new Uint32Array(data.buffer, data.byteOffset, data.length >>> 2);
  for (let p = 0; p <= n - 3; p++) {
    const h = (((data[p] << 16) ^ (data[p + 1] << 8) ^ data[p + 2]) * 2654435761) >>> 0;
    const idx = h >>> 17;
    const cur = head[idx];
    prev[p] = cur;
    head[idx] = p;
    let bl = 0, bd = 0, sl = 0, sd = 0;
    const maxL = Math.min(258, n - p);
    let limit = chainMax, steps = 0;
    let c = cur;
    while (c !== -1 && steps < limit) {
      steps++;
      const d = p - c;
      if (d > 32768) break;
      if (bl > 0) {
        if (bl >= maxL || data[c + bl] !== data[p + bl]) { c = prev[c]; continue; }
      } else if (data[c] !== data[p]) { c = prev[c]; continue; }
      let l = 0;
      if ((p & 3) === 0 && (c & 3) === 0) {
        while (l + 4 <= maxL && w32[(p >>> 2) + (l >>> 2)] === w32[(c >>> 2) + (l >>> 2)]) l += 4;
      }
      while (l < maxL && data[c + l] === data[p + l]) l++;
      if (l > bl) {
        bl = l; bd = d;
        if (d <= 1024) { sl = l; sd = d; }
        if (l >= 258) break;
        if (l >= breakAt) break;
        if (l >= 32 && reduceExtra !== Infinity) limit = Math.min(limit, steps + reduceExtra);
      } else if (d <= 1024 && l > sl) { sl = l; sd = d; }
      c = prev[c];
    }
    len[p] = bl; dist[p] = bd;
    shortLen[p] = sl; shortDist[p] = sd;
  }
  return { len, dist, shortLen, shortDist };
}

// Huffman code lengths for `freq` (Uint32Array), limited to maxLen.
// Returns null when no valid complete code can be built.
function huffmanLengths(freq: Uint32Array, maxLen: number): Uint8Array | null {
  const n = freq.length;
  const out = new Uint8Array(n);
  const syms: number[] = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return null;
  if (syms.length === 1) { out[syms[0]] = 1; return out; }
  // Build the Huffman tree by merging the two lightest nodes; the depth
  // of a symbol in the tree is its code length.
  const all: Array<{ w: number; s: number[]; left: number; right: number }> =
    syms.map((s) => ({ w: freq[s], s: [s], left: -1, right: -1 }));
  const h2: number[] = all.map((_, i) => i);
  const cmpN = (a: number, b: number): number => all[a].w - all[b].w || all[a].s[0] - all[b].s[0];
  while (h2.length > 1) {
    h2.sort(cmpN);
    const a = h2.shift() as number;
    const b = h2.shift() as number;
    const idx = all.length;
    all.push({ w: all[a].w + all[b].w, s: all[a].s.concat(all[b].s), left: a, right: b });
    h2.push(idx);
  }
  const depth = new Uint8Array(n);
  const walk = (node: number, d: number): void => {
    if (all[node].left === -1) { depth[all[node].s[0]] = d; return; }
    walk(all[node].left, d + 1);
    walk(all[node].right, d + 1);
  };
  walk(h2[0], 0);
  // Count codes per length, clamping overflow to maxLen.
  const blCount = new Uint16Array(maxLen + 2);
  let overflow = 0;
  for (const s of syms) {
    const l = depth[s];
    if (l > maxLen) { overflow++; blCount[maxLen]++; }
    else blCount[l]++;
  }
  // zlib-style overflow fixup: move one leaf down, drop one max code, twice
  // per overflow pair, until no code passes the limit.
  while (overflow > 0) {
    let bits = maxLen - 1;
    while (bits > 0 && blCount[bits] === 0) bits--;
    if (bits === 0) return null;
    blCount[bits]--;
    blCount[bits + 1] += 2;
    blCount[maxLen]--;
    overflow -= 2;
  }
  // Assign the shortest lengths to the most frequent symbols.
  const byFreq = syms.slice().sort((a, b) => freq[b] - freq[a] || a - b);
  let k = 0;
  for (let l = 1; l <= maxLen; l++) {
    for (let j = 0; j < blCount[l]; j++) out[byFreq[k++]] = l;
  }
  if (k !== syms.length) return null;
  // Exact Kraft check: the code must be complete (sum 2^-len == 1).
  let kraft = 0;
  for (const s of syms) kraft += 1 << (maxLen - out[s]);
  const target = 1 << maxLen;
  if (kraft !== target) {
    // Repair by nudging lengths, always moving the longest code: that
    // changes the Kraft sum by the smallest power of two available, which
    // divides the remaining gap, so the loop converges.
    let guard = 0;
    while (kraft !== target && guard++ < 500) {
      if (kraft > target) {
        // Lengthen a longest code that can still grow (tie: rarest).
        let cand = -1, candL = 0, candF = Infinity;
        for (const s of syms) {
          if (out[s] < maxLen && (out[s] > candL || (out[s] === candL && freq[s] < candF))) {
            candL = out[s]; candF = freq[s]; cand = s;
          }
        }
        if (cand < 0) return null;
        kraft -= 1 << (maxLen - out[cand]);
        out[cand]++;
        kraft += 1 << (maxLen - out[cand]);
      } else {
        // Shorten a longest code (tie: commonest).
        let cand = -1, candL = 0, candF = -1;
        for (const s of syms) {
          if (out[s] > 1 && (out[s] > candL || (out[s] === candL && freq[s] > candF))) {
            candL = out[s]; candF = freq[s]; cand = s;
          }
        }
        if (cand < 0) return null;
        kraft -= 1 << (maxLen - out[cand]);
        out[cand]--;
        kraft += 1 << (maxLen - out[cand]);
      }
    }
    if (kraft !== target) return null;
  }
  return out;
}

// Canonical Huffman codes from lengths; also the bit-reversed codes, which
// are what the stream carries (codes are written most-significant bit first).
function canonicalCodes(lengths: Uint8Array): { codes: Uint16Array; rev: Uint16Array } {
  let maxLen = 0;
  for (let i = 0; i < lengths.length; i++) if (lengths[i] > maxLen) maxLen = lengths[i];
  const blCount = new Uint16Array(maxLen + 1);
  for (let i = 0; i < lengths.length; i++) if (lengths[i] > 0) blCount[lengths[i]]++;
  const nextCode = new Uint16Array(maxLen + 2);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) { code = (code + blCount[bits - 1]) << 1; nextCode[bits] = code; }
  const codes = new Uint16Array(lengths.length);
  const rev = new Uint16Array(lengths.length);
  for (let s = 0; s < lengths.length; s++) {
    const l = lengths[s];
    if (l === 0) continue;
    codes[s] = nextCode[l];
    nextCode[l]++;
    let r = 0, c = codes[s];
    for (let i = 0; i < l; i++) { r = (r << 1) | (c & 1); c >>>= 1; }
    rev[s] = r;
  }
  return { codes, rev };
}

// ---------------------------------------------------------------------------
// Shortest-path DP over a byte range, under the current Huffman costs.
// Tokens: tokA = literal byte (0..255) or match length (3..258),
// tokB = 0 for a literal, distance for a match.
// ---------------------------------------------------------------------------

interface Tokens {
  count: number;
  a: Int32Array; // literal byte or match length
  b: Int32Array; // 0 or match distance
  start: Uint32Array; // input offset where the token starts
  freqLit: Uint32Array;
  freqDist: Uint32Array;
}

interface DpScratch {
  cost: Float64Array;
  preLen: Uint16Array;
  preDist: Uint16Array;
  litPart: Float64Array; // bit cost of the literal/length part of a match, by length
}

function dpParse(
  data: Uint8Array, m: Matches, start: number, end: number,
  litLen: Float64Array, distLen: Float64Array, sc: DpScratch, allLengths = false,
): Tokens {
  const span = end - start;
  const cost = sc.cost, preLen = sc.preLen, preDist = sc.preDist;
  cost.fill(Infinity, 0, span + 1);
  cost[0] = 0;
  preLen[0] = 0; preDist[0] = 0;
  const litPart = sc.litPart;
  for (let l = 3; l <= 258; l++) litPart[l] = litLen[257 + LEN_CODE_OF[l]] + LEN_EXTRA[LEN_CODE_OF[l]];
  for (let i = start; i < end; i++) {
    const ci = cost[i - start];
    if (ci === Infinity) continue;
    const oi = i - start;
    // Literal edge.
    const lc = ci + litLen[data[i]];
    if (lc < cost[oi + 1]) { cost[oi + 1] = lc; preLen[oi + 1] = 1; preDist[oi + 1] = 0; }
    // Match edges.
    let bl = m.len[i];
    const room = end - i;
    if (bl > room) bl = room;
    if (bl >= 3) {
      const dc = DIST_CODE_OF[m.dist[i]];
      const dp = ci + distLen[dc] + DIST_EXTRA[dc];
      if (allLengths) {
        for (let l = 3; l <= bl; l++) {
          const nc = dp + litPart[l];
          const j = i + l;
          if (nc < cost[j - start]) { cost[j - start] = nc; preLen[j - start] = l; preDist[j - start] = m.dist[i]; }
        }
      } else {
        for (let k = 0; k < 29; k++) {
          const b = LEN_BASE[k];
          if (b > bl) break;
          const mx = LEN_MAX[k] < bl ? LEN_MAX[k] : bl;
          let nc = dp + litPart[b];
          let j = i + b;
          if (nc < cost[j - start]) { cost[j - start] = nc; preLen[j - start] = b; preDist[j - start] = m.dist[i]; }
          if (mx !== b) {
            nc = dp + litPart[mx];
            j = i + mx;
            if (nc < cost[j - start]) { cost[j - start] = nc; preLen[j - start] = mx; preDist[j - start] = m.dist[i]; }
          }
        }
      }
    }
    // Short-distance match, at its full length only.
    let sl = m.shortLen[i];
    if (sl > room) sl = room;
    if (sl >= 3 && m.shortDist[i] !== m.dist[i]) {
      const dc = DIST_CODE_OF[m.shortDist[i]];
      const nc = ci + distLen[dc] + DIST_EXTRA[dc] + litPart[sl];
      const j = i + sl;
      if (nc < cost[j - start]) { cost[j - start] = nc; preLen[j - start] = sl; preDist[j - start] = m.shortDist[i]; }
    }
  }
  // Reconstruct backwards, then reverse into token order.
  const a = new Int32Array(span);
  const b = new Int32Array(span);
  const st = new Uint32Array(span);
  const freqLit = new Uint32Array(288);
  const freqDist = new Uint32Array(30);
  let count = 0;
  let j = end;
  while (j > start) {
    const l = preLen[j - start];
    if (l === 1) {
      a[count] = data[j - 1]; b[count] = 0; st[count] = j - 1;
      freqLit[data[j - 1]]++;
    } else {
      const d = preDist[j - start];
      a[count] = l; b[count] = d; st[count] = j - l;
      freqLit[257 + LEN_CODE_OF[l]]++;
      freqDist[DIST_CODE_OF[d]]++;
    }
    count++;
    j -= l;
  }
  // The walk above filled [0, count) in reverse token order; re-reverse
  // only the used prefix into fresh arrays.
  const aa = new Int32Array(count);
  const bb = new Int32Array(count);
  const ss = new Uint32Array(count);
  for (let i = 0; i < count; i++) { aa[i] = a[count - 1 - i]; bb[i] = b[count - 1 - i]; ss[i] = st[count - 1 - i]; }
  freqLit[256]++; // end of block
  return { count, a: aa, b: bb, start: ss, freqLit, freqDist };
}

// ---------------------------------------------------------------------------
// Dynamic-block header: RLE of code lengths, code-length code, exact bits.
// ---------------------------------------------------------------------------

interface DynHeader {
  hlit: number; hdist: number; hclen: number;
  clLen: Uint8Array;
  rle: Array<[number, number]>; // [symbol, repeat count] (count 0 for plain lengths)
  bits: number; // header bits excluding the 3 block-header bits
}

function dynamicHeader(litLen: Uint8Array, distLen: Uint8Array): DynHeader | null {
  let hlit = 257;
  for (let i = 287; i >= 257; i--) if (litLen[i] > 0) { hlit = i + 1; break; }
  let hdist = 1;
  for (let i = 29; i >= 0; i--) if (distLen[i] > 0) { hdist = i + 1; break; }
  const total = hlit + hdist;
  const lens = new Uint8Array(total);
  lens.set(litLen.subarray(0, hlit), 0);
  lens.set(distLen.subarray(0, hdist), hlit);
  const rle: Array<[number, number]> = [];
  let i = 0;
  while (i < total) {
    const v = lens[i];
    if (v === 0) {
      let run = 0;
      while (i + run < total && lens[i + run] === 0) run++;
      let r = run;
      while (r >= 11) { const take = Math.min(r, 138); rle.push([18, take]); r -= take; }
      if (r >= 3) { rle.push([17, r]); r = 0; }
      while (r > 0) { rle.push([0, 0]); r--; }
      i += run;
    } else {
      rle.push([v, 0]);
      let run = 1;
      while (i + run < total && lens[i + run] === v) run++;
      let r = run - 1;
      while (r >= 3) { const take = Math.min(r, 6); rle.push([16, take]); r -= take; }
      for (let k = 0; k < r; k++) rle.push([v, 0]);
      i += run;
    }
  }
  const clFreq = new Uint32Array(19);
  for (const [s] of rle) clFreq[s]++;
  let clLen = huffmanLengths(clFreq, 7);
  if (clLen === null) return null;
  // A code-length code of a single symbol is not a complete code; give a
  // second, unused symbol length 1 so the code is complete.
  let used = 0;
  for (let s = 0; s < 19; s++) if (clLen[s] > 0) used++;
  if (used === 1) {
    for (let s = 0; s < 19; s++) {
      if (clLen[s] === 0) { clLen[s] = 1; break; }
    }
  }
  let hclen = 4;
  for (let k = 18; k >= 4; k--) if (clLen[CL_ORDER[k]] > 0) { hclen = k + 1; break; }
  let bits = 5 + 5 + 4 + hclen * 3;
  for (const [s, c] of rle) {
    bits += clLen[s];
    if (s === 16) bits += 2;
    else if (s === 17) bits += 3;
    else if (s === 18) bits += 7;
  }
  return { hlit, hdist, hclen, clLen, rle, bits };
}

// Exact token bits of a token stream under given lengths (excludes the
// 3 block-header bits and the dynamic header itself).
function tokenBits(t: Tokens, litLen: ArrayLike<number>, distLen: ArrayLike<number>): number {
  let bits = litLen[256];
  for (let i = 0; i < t.count; i++) {
    if (t.b[i] === 0) bits += litLen[t.a[i]];
    else {
      const lc = LEN_CODE_OF[t.a[i]];
      bits += litLen[257 + lc] + LEN_EXTRA[lc];
      const dc = DIST_CODE_OF[t.b[i]];
      bits += distLen[dc] + DIST_EXTRA[dc];
    }
  }
  return bits;
}

// ---------------------------------------------------------------------------
// Bit writer (LSB-first packing) and block writers.
// ---------------------------------------------------------------------------

class BitWriter {
  buf: Uint8Array;
  pos = 0;
  acc = 0;
  cnt = 0;
  constructor(size: number) { this.buf = new Uint8Array(size); }
  ensure(n: number): void {
    if (this.pos + n >= this.buf.length) {
      const bigger = new Uint8Array(Math.max(this.buf.length * 2, this.pos + n + 1024));
      bigger.set(this.buf.subarray(0, this.pos));
      this.buf = bigger;
    }
  }
  // Write the low `n` bits of `v`, least-significant bit first.
  writeBits(v: number, n: number): void {
    this.acc |= (v & ((1 << n) - 1)) << this.cnt;
    this.cnt += n;
    while (this.cnt >= 8) {
      this.ensure(1);
      this.buf[this.pos++] = this.acc & 0xff;
      this.acc >>>= 8;
      this.cnt -= 8;
    }
  }
  // Write a Huffman code given its bit-reversed form and length.
  writeCode(rev: number, n: number): void { this.writeBits(rev, n); }
  finish(): Uint8Array {
    if (this.cnt > 0) {
      this.buf[this.pos++] = this.acc & 0xff;
      this.acc = 0; this.cnt = 0;
    }
    return this.buf.subarray(0, this.pos);
  }
  // Align to the next byte boundary, discarding the partial byte.
  align(): void {
    if (this.cnt > 0) {
      this.buf[this.pos++] = this.acc & 0xff;
      this.acc = 0; this.cnt = 0;
    }
  }
}

function writeTokens(w: BitWriter, t: Tokens, litRev: Uint16Array, litLen: Uint8Array, distRev: Uint16Array, distLen: Uint8Array): void {
  for (let i = 0; i < t.count; i++) {
    if (t.b[i] === 0) {
      const s = t.a[i];
      w.writeCode(litRev[s], litLen[s]);
    } else {
      const lc = LEN_CODE_OF[t.a[i]];
      const sym = 257 + lc;
      w.writeCode(litRev[sym], litLen[sym]);
      w.writeBits(t.a[i] - LEN_BASE[lc], LEN_EXTRA[lc]);
      const dc = DIST_CODE_OF[t.b[i]];
      w.writeCode(distRev[dc], distLen[dc]);
      w.writeBits(t.b[i] - DIST_BASE[dc], DIST_EXTRA[dc]);
    }
  }
  w.writeCode(litRev[256], litLen[256]);
}

// Write one dynamic block; returns false when the lengths are unusable.
function writeDynamicBlock(w: BitWriter, t: Tokens, litLen: Uint8Array, distLen: Uint8Array, last: boolean): boolean {
  const hdr = dynamicHeader(litLen, distLen);
  if (hdr === null) return false;
  const litC = canonicalCodes(litLen);
  const distC = canonicalCodes(distLen);
  const clC = canonicalCodes(hdr.clLen);
  w.writeBits(last ? 1 : 0, 1);
  w.writeBits(2, 2); // BTYPE 10
  w.writeBits(hdr.hlit - 257, 5);
  w.writeBits(hdr.hdist - 1, 5);
  w.writeBits(hdr.hclen - 4, 4);
  for (let k = 0; k < hdr.hclen; k++) w.writeBits(hdr.clLen[CL_ORDER[k]], 3);
  for (const [s, c] of hdr.rle) {
    w.writeCode(clC.rev[s], hdr.clLen[s]);
    if (s === 16) w.writeBits(c - 3, 2);
    else if (s === 17) w.writeBits(c - 3, 3);
    else if (s === 18) w.writeBits(c - 11, 7);
  }
  writeTokens(w, t, litC.rev, litLen, distC.rev, distLen);
  return true;
}

function writeFixedBlock(w: BitWriter, t: Tokens, last: boolean): void {
  w.writeBits(last ? 1 : 0, 1);
  w.writeBits(1, 2); // BTYPE 01
  writeTokens(w, t, FIXED_LIT_CODE.rev, FIXED_LIT_LEN_U8, FIXED_DIST_CODE.rev, FIXED_DIST_LEN_U8);
}

// Write one stored block over raw bytes [from, to).
function writeStoredBlock(w: BitWriter, data: Uint8Array, from: number, to: number, last: boolean): void {
  w.writeBits(last ? 1 : 0, 1);
  w.writeBits(0, 2); // BTYPE 00
  w.align();
  let at = from;
  // A stored block holds at most 65535 bytes; the caller splits longer runs.
  const len = to - at;
  w.ensure(len + 4);
  w.buf[w.pos++] = len & 0xff;
  w.buf[w.pos++] = len >>> 8;
  w.buf[w.pos++] = ~len & 0xff;
  w.buf[w.pos++] = (~len >>> 8) & 0xff;
  w.buf.set(data.subarray(at, to), w.pos);
  w.pos += len;
}

// ---------------------------------------------------------------------------
// Greedy iterative block splitting. Segment costs for selection come from
// the global token stream's per-segment frequencies (entropy estimate for
// the dynamic case, exact fixed and stored costs). After splits are chosen
// each block is re-parsed with its own Huffman costs and the better of the
// global parse and the re-parse wins per block; the split total must beat
// the unsplit total on actual bits or the split is dropped.
// ---------------------------------------------------------------------------

const LOG2TAB = new Float64Array(400001);
for (let i = 1; i < LOG2TAB.length; i++) LOG2TAB[i] = Math.log2(i);

function segmentCost(
  prefLit: Uint32Array[], prefDist: Uint32Array[], prefRaw: Uint32Array,
  a: number, b: number, n: number,
): number {
  // Frequencies of tokens [a, b) from prefix sums at candidate indices.
  const fl = new Uint32Array(288);
  const fd = new Uint32Array(30);
  const pa = prefLit[a], pb = prefLit[b];
  const qa = prefDist[a], qb = prefDist[b];
  let litTotal = 0, distTotal = 0, eLit = 0, eDist = 0;
  for (let s = 0; s < 288; s++) {
    const f = pb[s] - pa[s];
    if (f > 0) { fl[s] = f; litTotal += f; eLit += f * LOG2TAB[f]; }
  }
  for (let s = 0; s < 30; s++) {
    const f = qb[s] - qa[s];
    if (f > 0) { fd[s] = f; distTotal += f; eDist += f * LOG2TAB[f]; }
  }
  // Dynamic estimate: entropy of each alphabet plus a header allowance.
  let dynBits = 3 + 320;
  if (litTotal > 0) dynBits += litTotal * Math.log2(litTotal) - eLit;
  if (distTotal > 0) dynBits += distTotal * Math.log2(distTotal) - eDist;
  // Exact fixed-block bits.
  let fixedBits = 3 + 7; // header + end of block
  for (let s = 0; s < 288; s++) if (fl[s] > 0) fixedBits += fl[s] * FIXED_LIT_LEN[s];
  for (let s = 0; s < 30; s++) if (fd[s] > 0) fixedBits += fd[s] * 5;
  // Stored-block bits.
  const rawBytes = prefRaw[b] - prefRaw[a];
  const storedBits = 3 + 4 + Math.ceil(rawBytes / 65535) * 40 + rawBytes * 8;
  return Math.min(dynBits, fixedBits, storedBits);
}

interface SplitChoice { splits: number[]; totalBits: number }

// Greedy split selection over the global token stream.
function chooseSplits(t: Tokens, n: number, rowStarts: Uint32Array): number[] {
  const count = t.count;
  if (count < 8) return [];
  const rowSet = new Set<number>(rowStarts);
  const cands: number[] = [];
  for (let j = 1; j < count; j++) {
    if (j % 1024 === 0 || rowSet.has(t.start[j])) cands.push(j);
  }
  if (cands.length === 0) return [];
  // Prefix frequencies at candidate boundaries: index 0 covers no tokens,
  // index k (1..cands.length) covers tokens [0, cands[k-1]), and the last
  // index covers all tokens.
  const prefLit: Uint32Array[] = [new Uint32Array(288)];
  const prefDist: Uint32Array[] = [new Uint32Array(30)];
  const prefRaw: Uint32Array = new Uint32Array(cands.length + 2);
  prefRaw[0] = 0;
  let ci = 0;
  const curL = new Uint32Array(288);
  const curD = new Uint32Array(30);
  for (let j = 0; j < count; j++) {
    while (ci < cands.length && cands[ci] === j) {
      prefLit.push(curL.slice());
      prefDist.push(curD.slice());
      prefRaw[ci + 1] = t.start[j];
      ci++;
    }
    if (t.b[j] === 0) curL[t.a[j]]++;
    else { curL[257 + LEN_CODE_OF[t.a[j]]]++; curD[DIST_CODE_OF[t.b[j]]]++; }
  }
  prefLit.push(curL.slice());
  prefDist.push(curD.slice());
  prefRaw[cands.length + 1] = n;
  // pref arrays are indexed by candidate position: pref[k] covers tokens
  // [0, cand[k]) for k >= 1, pref[0] covers none. Map candidate token j to
  // its prefix index via a lookup.
  const candIndex = new Map<number, number>();
  cands.forEach((j, k) => candIndex.set(j, k + 1));
  const costCache = new Map<string, number>();
  const seg = (a: number, b: number): number => {
    const key = a + ',' + b;
    const hit = costCache.get(key);
    if (hit !== undefined) return hit;
    // a and b are candidate prefix indices (0..cands.length+1); the last
    // index covers all tokens.
    const v = segmentCost(prefLit, prefDist, prefRaw, a, b, n);
    costCache.set(key, v);
    return v;
  };
  // Boundaries as prefix indices: 0 and cands.length+1.
  const bounds = [0, cands.length + 1];
  const splitSet = new Set<number>();
  let total = seg(0, cands.length + 1);
  for (let round = 0; round < 15; round++) {
    let bestDelta = 0, bestCand = -1;
    for (const j of cands) {
      if (splitSet.has(j)) continue;
      const k = candIndex.get(j) as number;
      // Find the segment (s, e) in prefix-index space containing k.
      const sorted = [...bounds].sort((x, y) => x - y);
      let s = 0, e = cands.length + 1;
      for (let q = 0; q + 1 < sorted.length; q++) {
        if (sorted[q] < k && k < sorted[q + 1]) { s = sorted[q]; e = sorted[q + 1]; break; }
      }
      const segStartByte = s === 0 ? 0 : (s <= cands.length ? t.start[cands[s - 1]] : n);
      const segEndByte = e > cands.length ? n : t.start[cands[e - 1]];
      const splitByte = t.start[j];
      if (splitByte - segStartByte < 4096 || segEndByte - splitByte < 4096) continue;
      const delta = seg(s, e) - seg(s, k) - seg(k, e);
      if (delta > bestDelta) { bestDelta = delta; bestCand = j; }
    }
    if (bestCand < 0 || bestDelta < 0.0005 * total) break;
    splitSet.add(bestCand);
    bounds.push(candIndex.get(bestCand) as number);
    total -= bestDelta;
  }
  return [...splitSet].sort((a, b) => a - b);
}

// ---------------------------------------------------------------------------
// Optimal encoder driver: iterated Huffman costs, then block splitting.
// ---------------------------------------------------------------------------

const FIXED_LIT_LEN_U8 = new Uint8Array(288);
for (let i = 0; i < 288; i++) FIXED_LIT_LEN_U8[i] = FIXED_LIT_LEN[i];
const FIXED_DIST_LEN_U8 = new Uint8Array(30).fill(5);
const FIXED_LIT_CODE = canonicalCodes(FIXED_LIT_LEN_U8);
const FIXED_DIST_CODE = canonicalCodes(FIXED_DIST_LEN_U8);

function floatFromU8(u: Uint8Array): Float64Array {
  const f = new Float64Array(u.length);
  for (let i = 0; i < u.length; i++) f[i] = u[i];
  return f;
}

function dummyDistLen(): Uint8Array {
  const d = new Uint8Array(30);
  d[0] = 1;
  return d;
}

// Analytic bits of one block: the cheapest of dynamic, fixed and stored.
function blockAnalyticBits(t: Tokens, litLen: Uint8Array, distLen: Uint8Array, rawLen: number): number {
  const hdr = dynamicHeader(litLen, distLen);
  const dyn = hdr === null ? Infinity : 3 + hdr.bits + tokenBits(t, litLen, distLen);
  const fix = 3 + tokenBits(t, FIXED_LIT_LEN_U8, FIXED_DIST_LEN_U8);
  const stored = 3 + 4 + Math.ceil(rawLen / 65535) * 40 + rawLen * 8;
  return Math.min(dyn, fix, stored);
}

function sliceTokens(t: Tokens, from: number, to: number): Tokens {
  const count = to - from;
  const a = new Int32Array(count);
  const b = new Int32Array(count);
  const start = new Uint32Array(count);
  const freqLit = new Uint32Array(288);
  const freqDist = new Uint32Array(30);
  for (let i = 0; i < count; i++) {
    a[i] = t.a[from + i]; b[i] = t.b[from + i]; start[i] = t.start[from + i];
    if (b[i] === 0) freqLit[a[i]]++;
    else { freqLit[257 + LEN_CODE_OF[a[i]]]++; freqDist[DIST_CODE_OF[b[i]]]++; }
  }
  freqLit[256]++;
  return { count, a, b, start, freqLit, freqDist };
}

interface BlockOut {
  tokens: Tokens;
  litLen: Uint8Array;
  distLen: Uint8Array;
  useFixed: boolean;
  useStored: boolean;
  byteStart: number;
  byteEnd: number;
}

function zlibWrap(deflateBytes: Uint8Array, raw: Uint8Array): Uint8Array {
  const out = new Uint8Array(2 + deflateBytes.length + 4);
  out[0] = 0x78; out[1] = 0x9c;
  out.set(deflateBytes, 2);
  const ad = adler32(raw);
  const at = 2 + deflateBytes.length;
  out[at] = (ad >>> 24) & 0xff;
  out[at + 1] = (ad >>> 16) & 0xff;
  out[at + 2] = (ad >>> 8) & 0xff;
  out[at + 3] = ad & 0xff;
  return out;
}

interface Encoded { zlib: Uint8Array; bits: number }

function optimalEncode(data: Uint8Array, chainMax: number, maxIter: number, rowStarts: Uint32Array, allowSplit = true, allLengths = false, breakAt = 128, reduceExtra = 16): Encoded {
  const n = data.length;
  const m = findMatches(data, chainMax, breakAt, reduceExtra);
  const sc: DpScratch = {
    cost: new Float64Array(n + 1),
    preLen: new Uint16Array(n + 1),
    preDist: new Uint16Array(n + 1),
    litPart: new Float64Array(259),
  };
  let litLenF: Float64Array = FIXED_LIT_LEN;
  let distLenF: Float64Array = FIXED_DIST_LEN;
  let best: { tokens: Tokens; litLen: Uint8Array; distLen: Uint8Array; bits: number } | null = null;
  let prevBits = Infinity;
  for (let iter = 0; iter < maxIter; iter++) {
    const t = dpParse(data, m, 0, n, litLenF, distLenF, sc, allLengths);
    let litU8 = huffmanLengths(t.freqLit, 15);
    if (litU8 === null) litU8 = FIXED_LIT_LEN_U8.slice();
    let distU8 = huffmanLengths(t.freqDist, 15);
    if (distU8 === null) distU8 = dummyDistLen();
    const bits = blockAnalyticBits(t, litU8, distU8, n);
    if (best === null || bits < best.bits) best = { tokens: t, litLen: litU8, distLen: distU8, bits };
    if (iter >= 1) {
      if (bits >= prevBits) break;
      if ((prevBits - bits) / prevBits < 0.0005) break;
    }
    prevBits = bits;
    litLenF = floatFromU8(litU8);
    distLenF = floatFromU8(distU8);
  }
  const bestTokens = (best as { tokens: Tokens }).tokens;
  // Block splitting.
  let blocks: BlockOut[] | null = null;
  const splits = allowSplit ? chooseSplits(bestTokens, n, rowStarts) : [];
  if (splits.length > 0) {
    const bounds = [0, ...splits, bestTokens.count];
    const cand: BlockOut[] = [];
    let splitBits = 0;
    for (let bi = 0; bi + 1 < bounds.length; bi++) {
      const sTok = bounds[bi], eTok = bounds[bi + 1];
      const byteStart = bestTokens.start[sTok];
      const byteEnd = eTok < bestTokens.count ? bestTokens.start[eTok] : n;
      const rawLen = byteEnd - byteStart;
      const sub = sliceTokens(bestTokens, sTok, eTok);
      const subLit = huffmanLengths(sub.freqLit, 15) ?? FIXED_LIT_LEN_U8.slice();
      const subDist = huffmanLengths(sub.freqDist, 15) ?? dummyDistLen();
      const subBits = blockAnalyticBits(sub, subLit, subDist, rawLen);
      // v5: no per-block re-parse. Re-parsing each block under its own
      // Huffman costs bought ~1,100-1,600 bytes on the largest images but
      // cost a full extra DP pass (~0.5 s each); the sliced global tokens
      // with per-block Huffman lengths keep most of the split gain for a
      // fraction of the time. (A small-data-only re-parse was tried: it
      // recovered 767 bytes for +0.95 s and left only 0.25 s of time
      // margin, so it was dropped — time margin is noisy, score is not.)
      // The split still has to beat the unsplit total on actual bits
      // or it is dropped below.
      cand.push({ tokens: sub, litLen: subLit, distLen: subDist, useFixed: false, useStored: false, byteStart, byteEnd });
      splitBits += subBits;
    }
    if (splitBits < (best as { bits: number }).bits) blocks = cand;
  }
  // Decide each block's type and write the stream.
  const outBlocks: BlockOut[] = blocks ?? [{
    tokens: bestTokens,
    litLen: (best as { litLen: Uint8Array }).litLen,
    distLen: (best as { distLen: Uint8Array }).distLen,
    useFixed: false, useStored: false, byteStart: 0, byteEnd: n,
  }];
  let totalBits = 0;
  for (const bl of outBlocks) {
    const rawLen = bl.byteEnd - bl.byteStart;
    const hdr = dynamicHeader(bl.litLen, bl.distLen);
    const dyn = hdr === null ? Infinity : 3 + hdr.bits + tokenBits(bl.tokens, bl.litLen, bl.distLen);
    const fix = 3 + tokenBits(bl.tokens, FIXED_LIT_LEN_U8, FIXED_DIST_LEN_U8);
    const stored = 3 + 4 + Math.ceil(rawLen / 65535) * 40 + rawLen * 8;
    if (stored <= dyn && stored <= fix) { bl.useStored = true; totalBits += stored; }
    else if (fix <= dyn) { bl.useFixed = true; totalBits += fix; }
    else totalBits += dyn;
  }
  const w = new BitWriter(Math.ceil(totalBits / 8) + 1024);
  outBlocks.forEach((bl, bi) => {
    const last = bi === outBlocks.length - 1;
    if (bl.useStored) {
      let at = bl.byteStart;
      while (at < bl.byteEnd) {
        const to = Math.min(bl.byteEnd, at + 65535);
        writeStoredBlock(w, data, at, to, last && to === bl.byteEnd);
        at = to;
      }
      if (bl.byteStart === bl.byteEnd) writeStoredBlock(w, data, bl.byteStart, bl.byteEnd, last);
    } else if (bl.useFixed) {
      writeFixedBlock(w, bl.tokens, last);
    } else if (!writeDynamicBlock(w, bl.tokens, bl.litLen, bl.distLen, last)) {
      writeFixedBlock(w, bl.tokens, last);
    }
  });
  return { zlib: zlibWrap(w.finish(), data), bits: totalBits };
}

// ---------------------------------------------------------------------------
// Per-instance driver: screen, filter, encode, keep the smallest actual PNG.
// ---------------------------------------------------------------------------

interface FormScreen {
  form: Form;
  best: Screened;
  bestFixed: Screened | null;
  brute: Screened | null;
}

function bytesEqual(a: Uint8Array, b: Uint8Array): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function encodeInstance(rgba: Uint8Array): Uint8Array {
  const forms = formsOf(rgba);
  const screened: FormScreen[] = [];
  for (const form of forms) {
    const all = screenFixed(form);
    let best = all[0];
    let bestFixed: Screened | null = null;
    for (const s of all) {
      if (s.bytes < best.bytes) best = s;
      if (bestFixed === null || s.bytes < bestFixed.bytes) bestFixed = s;
    }
    screened.push({ form, best, bestFixed, brute: null });
  }
  // Phase 2: brute filtering, channel form only, and only when it can
  // still win — its fixed best within 12% of the global fixed best.
  // Per-row brute beats the best single filter by at most ~5% on practice
  // (i004: 111,528 -> 106,259), so a form more than 12% behind on fixed
  // filters cannot win via brute; skipping its brute changes nothing.
  // The fixed winner always qualifies, so a skipped form can never be
  // the final winner. (The palette-luminance brute is dropped outright:
  // it never won on practice, and its form's best fixed filter already
  // decides the palette side.)
  const fixedBest = Math.min(...screened.map((s) => s.best.bytes));
  for (const fs of screened) {
    if (fs.form.kind === 'channel' && fs.best.bytes <= fixedBest * 1.12) {
      const b = screenBrute(fs.form);
      fs.brute = b;
      if (b.bytes < fs.best.bytes) fs.best = b;
    }
  }
  const palette = screened.filter((s) => s.form.kind.startsWith('palette'));
  const channel = screened.find((s) => s.form.kind === 'channel') as FormScreen;
  const paletteBest = palette.length > 0
    ? palette.reduce((a, b) => (a.best.bytes <= b.best.bytes ? a : b))
    : null;
  const top2: FormScreen[] = [];
  if (paletteBest !== null) top2.push(paletteBest);
  top2.push(channel);
  top2.sort((a, b) => a.best.bytes - b.best.bytes);
  const screenWinner = top2[0];
  const sz = screenWinner.best.bytes;
  // Matcher settings, by data size. Small/flat data gets a deep chain with
  // no early exit (the early exits lose the 258-length matches flat data
  // depends on); larger data gets a gentler search, which costs little
  // there. (Ablation: i005 palette, chain 512 no-early-exit 15,342 vs
  // chain 128 with exits 17,008.) Huffman iterations are capped at 3 for
  // every image: iterations 4-5 gain ~190 bytes on a 3.7 MB image but cost
  // ~1.6 s each, and the run must stay under 40 s.
  // V4 variant 3: chain 1024 WITHOUT allLengths on small images only
  // (screen winner's zlib-6 bytes sz < 30000, i.e. i001/i005/i008).
  // Tests whether the deeper chain alone buys most of the it7 gain for
  // far less time than the allLengths DP edges. Palette forms of larger
  // images keep chain 512; medium/large keep chain 256. allLengths stays
  // false everywhere (the call site still passes hardcoded false).
  const settingsFor = (form: Form): { chain: number; iter: number; breakAt: number; reduceExtra: number } => {
    if (sz < 30000) return { chain: 1024, iter: 3, breakAt: 258, reduceExtra: Infinity };
    if (form.kind.startsWith('palette')) return { chain: 512, iter: 3, breakAt: 258, reduceExtra: Infinity };
    return { chain: 256, iter: 2, breakAt: 128, reduceExtra: 32 };
  };

  // Filter candidates (no DP filter: ablation shows it loses to brute on
  // every tested instance, e.g. i004 channel 153,025 vs brute 97,802 and
  // i005 palette 20,366 vs fixed0 17,008 — the DP's previous-row-only
  // cost model systematically prefers filter 0). Brute is the primary
  // per-row chooser; best-fixed is the rival.
  interface Dataset { form: Form; kind: string; order: number; data: Uint8Array; z6: number }
  const datasets: Dataset[] = [];
  for (const fs of top2) {
    if (fs.bestFixed !== null) {
      datasets.push({ form: fs.form, kind: 'fixed', order: 1, data: fs.bestFixed.data, z6: fs.bestFixed.bytes });
    }
  }
  if (screenWinner.brute !== null) {
    const bd = screenWinner.brute.data;
    if (!datasets.some((d) => d.form === screenWinner.form && bytesEqual(d.data, bd))) {
      datasets.push({ form: screenWinner.form, kind: 'brute', order: 2, data: bd, z6: screenWinner.brute.bytes });
    }
  }
  datasets.sort((a, b) => a.z6 - b.z6);
  // Encode the best dataset only. A second dataset within 2% was tried
  // in iteration 3 and cost a full encode on i003/i006/i008 for a
  // coin-flip gain; with the run at 57.6s against a 40s bar, the time
  // is better spent on a deeper search of the single best dataset.
  const toEncode = datasets.slice(0, 1);

  interface Cand { form: Form; order: number; bytes: number; zlib: Uint8Array }
  const cands: Cand[] = [];
  for (const ds of toEncode) {
    const st = settingsFor(ds.form);
    const stride = WIDTH * ds.form.bpp;
    const rowStarts = new Uint32Array(HEIGHT);
    for (let y = 0; y < HEIGHT; y++) rowStarts[y] = y * (stride + 1);
    const enc = optimalEncode(ds.data, st.chain, st.iter, rowStarts, true, false, st.breakAt, st.reduceExtra);
    cands.push({ form: ds.form, order: ds.order, bytes: enc.zlib.length + ds.form.chunkBytes, zlib: enc.zlib });
  }
  // Safety net: the screen winner's best dataset at zlib level 9. (When
  // the winner has no brute choice, its best-fixed data is used.)
  const netData = screenWinner.brute !== null ? screenWinner.brute.data : screenWinner.best.data;
  {
    const z9 = deflateSync(netData, {
      level: 9, memLevel: 9, strategy: zlibConstants.Z_DEFAULT_STRATEGY, windowBits: 15,
    });
    cands.push({ form: screenWinner.form, order: 3, bytes: z9.length + screenWinner.form.chunkBytes, zlib: new Uint8Array(z9.buffer, z9.byteOffset, z9.length) });
  }
  let win = cands[0];
  for (const c of cands) {
    if (c.bytes < win.bytes || (c.bytes === win.bytes && c.order < win.order)) win = c;
  }
  const chunks: Array<[string, Uint8Array]> = [['IHDR', ihdrOf(WIDTH, HEIGHT, win.form.colourType)]];
  if (win.form.plte !== null) chunks.push(['PLTE', win.form.plte]);
  if (win.form.trns !== null) chunks.push(['tRNS', win.form.trns]);
  chunks.push(['IDAT', win.zlib]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// Fallback: the screen winner written with its zlib level 6 stream.
function fallbackPng(rgba: Uint8Array): Uint8Array {
  const forms = formsOf(rgba);
  let best: Screened | null = null;
  for (const form of forms) {
    for (const s of screenFixed(form)) {
      if (best === null || s.bytes < best.bytes) best = s;
    }
  }
  if (best === null) throw new Error('no form');
  const z = deflateSync(best.data, SCREEN);
  const chunks: Array<[string, Uint8Array]> = [['IHDR', ihdrOf(WIDTH, HEIGHT, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', new Uint8Array(z.buffer, z.byteOffset, z.length)]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// Last-resort stored PNG, colour type 6, every row unfiltered.
function storedPng(rgba: Uint8Array): Uint8Array {
  const stride = WIDTH * 4;
  const raw = new Uint8Array(HEIGHT * (stride + 1));
  for (let y = 0; y < HEIGHT; y++) raw.set(rgba.subarray(y * stride, (y + 1) * stride), y * (stride + 1) + 1);
  return pngOf([
    ['IHDR', ihdrOf(WIDTH, HEIGHT, 6)],
    ['IDAT', storedZlib(raw)],
    ['IEND', new Uint8Array(0)],
  ]);
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------

function main(): void {
  const inputDir = process.argv[2] ?? '/input';
  const outputDir = process.argv[3] ?? '/output';
  let failed = false;
  for (const id of IDS) {
    try {
      const bytes = readFileSync(join(inputDir, id, 'image.png'));
      const dec = decodePng(new Uint8Array(bytes));
      if (dec === null || dec.width !== WIDTH || dec.height !== HEIGHT) {
        process.stderr.write('cannot decode ' + id + '\n');
        failed = true;
        continue;
      }
      let png: Uint8Array | null = null;
      try { png = encodeInstance(dec.rgba); } catch { png = null; }
      if (png === null) {
        try { png = fallbackPng(dec.rgba); } catch { png = null; }
      }
      if (png === null) png = storedPng(dec.rgba);
      let written = false;
      for (let attempt = 0; attempt < 2 && !written; attempt++) {
        try {
          mkdirSync(join(outputDir, id), { recursive: true });
          writeFileSync(join(outputDir, id, 'image.png'), png);
          written = true;
        } catch { /* one retry */ }
      }
      if (!written) {
        process.stderr.write('cannot write ' + id + '\n');
        failed = true;
      }
    } catch {
      process.stderr.write('failed ' + id + '\n');
      failed = true;
    }
  }
  process.exitCode = failed ? 1 : 0;
}

main();
