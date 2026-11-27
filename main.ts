// PNG Squeezer — squeezes 1280x720 RGBA screenshots into the smallest lossless PNG.
// Written for make.fun's png-squeeze-01-run-20261127 (Node 22, no installs, 60 s wall
// for 8 images, deterministic: the same input always writes the same bytes).
//
// Pipeline per image:
//   1. decode the stored PNG to RGBA,
//   2. analyse it (opaque? grey? at most 256 colours? one transparent key?),
//   3. screen every exact form it can take (palette by count / by luminance, grey,
//      grey+alpha, RGB, RGBA, tRNS key) under every filter choice (fixed filters,
//      minimum-sum, fewest-pairs, brute force by real zlib cost), weighed by zlib
//      level 6 plus the PLTE/tRNS chunk bytes, and keep the smallest,
//   4. re-encode the winner's filtered data with the best of a few zlib level 9
//      settings (and, when it lands, with the optimal-parse deflate in §5),
//   5. write a strict PNG: only IHDR, PLTE, tRNS, IDAT, IEND, bit depth 8.
import { inflateSync, deflateSync, constants as zlibConstants } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// §1. PNG container: CRC-32, chunk writer, decoder (colour type 6 in, any of
// the five filters out), IHDR builder.
// ---------------------------------------------------------------------------

const PNG_SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);

const CRC_TABLE: Int32Array = (() => {
  const table = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    table[n] = c;
  }
  return table;
})();

function crc32(bytes: Uint8Array, start: number, end: number): number {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32(bytes: Uint8Array): number {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length; ) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

const asciiBytes = (s: string): Uint8Array => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

/** A PNG file of [type, data] chunks: signature, then length + type + data + CRC. */
function pngOf(chunks: Array<[string, Uint8Array]>): Uint8Array {
  let size = PNG_SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(PNG_SIGNATURE, 0);
  let at = PNG_SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(asciiBytes(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

/** IHDR data: width, height, bit depth 8, colour type, compression 0, filter 0. */
function ihdrOf(width: number, height: number, colourType: number): Uint8Array {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

function paethPredictor(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

interface DecodedImage {
  width: number;
  height: number;
  rgba: Uint8Array;
}

/** Decode a colour-type-6, bit-depth-8, non-interlaced PNG to RGBA. */
function decodePng(bytes: Uint8Array): DecodedImage {
  if (bytes.length < PNG_SIGNATURE.length || PNG_SIGNATURE.some((b, i) => bytes[i] !== b)) {
    throw new Error('input is not a PNG');
  }
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = PNG_SIGNATURE.length;
  let width = 0;
  let height = 0;
  let colourType = -1;
  const idat: Uint8Array[] = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    if (at + 12 > bytes.length) throw new Error('truncated chunk header');
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) throw new Error('chunk overruns file');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) {
      throw new Error(`${type} chunk fails its CRC`);
    }
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      width = dv.getUint32(0);
      height = dv.getUint32(4);
      if (data[8] !== 8) throw new Error('input bit depth is not 8');
      colourType = data[9];
      if (colourType !== 6) throw new Error('input colour type is not 6 (RGBA)');
      if (data[12] !== 0) throw new Error('input is interlaced');
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      ended = true;
    } else if (type !== 'PLTE' && type !== 'tRNS') {
      throw new Error(`unexpected ${type} chunk in input`);
    }
  }
  if (!ended || idat.length === 0) throw new Error('input has no IEND or no IDAT');
  const stride = width * 4;
  const expected = height * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), {
    maxOutputLength: expected + 1,
  });
  if (raw.length !== expected) throw new Error('input IDAT inflates to the wrong size');
  // Unfilter in place, row by row.
  const rgba = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) throw new Error(`row ${y} has filter type ${ft}`);
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) {
      rgba.set(raw.subarray(src, src + stride), o);
    } else if (ft === 1) {
      for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (i >= 4 ? rgba[o + i - 4] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (y > 0 ? rgba[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) {
        rgba[o + i] =
          raw[src + i] + (((i >= 4 ? rgba[o + i - 4] : 0) + (y > 0 ? rgba[p + i] : 0)) >> 1);
      }
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= 4 ? rgba[o + i - 4] : 0;
        const b = y > 0 ? rgba[p + i] : 0;
        const c = y > 0 && i >= 4 ? rgba[p + i - 4] : 0;
        rgba[o + i] = raw[src + i] + paethPredictor(a, b, c);
      }
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------------------
// §2. Analysis: what the image holds, and the exact forms it can take.
// A colour is one 32-bit key (r, g, b, a) so a Map counts it in one lookup.
// ---------------------------------------------------------------------------

interface ColourEntry {
  r: number;
  g: number;
  b: number;
  a: number;
  key: number;
  count: number;
}

interface Analysis {
  opaque: boolean;
  grey: boolean;
  /** Null when the image holds more than 256 distinct colours. */
  colours: ColourEntry[] | null;
}

function analyse(rgba: Uint8Array): Analysis {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map<number, number>();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d];
    const g = rgba[d + 1];
    const b = rgba[d + 2];
    const a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      const key = (((r << 8) | g) << 8) | b;
      const full = (key * 256 + a) >>> 0;
      const k = counts.get(full);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(full, 1);
      } else {
        counts.set(full, k + 1);
      }
    }
  }
  if (many) return { opaque, grey, colours: null };
  const colours: ColourEntry[] = [];
  for (const [full, count] of counts) {
    colours.push({
      r: (full >>> 24) & 0xff,
      g: (full >>> 16) & 0xff,
      b: (full >>> 8) & 0xff,
      a: full & 0xff,
      key: full,
      count,
    });
  }
  return { opaque, grey, colours };
}

/**
 * The one fully transparent value the image may key by tRNS instead of an
 * alpha channel: every pixel is opaque or that exact value at alpha 0, and no
 * opaque pixel uses the same value. Null when there is none.
 */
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

function samplesOf(rgba: Uint8Array, colourType: number): Uint8Array {
  const n = rgba.length >>> 2;
  if (colourType === 6) return rgba;
  const ch = colourType === 0 ? 1 : colourType === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (colourType === 0) {
      out[s] = rgba[d];
    } else if (colourType === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

interface Form {
  colourType: number;
  bpp: number;
  samples: Uint8Array;
  plte: Uint8Array | null;
  trns: Uint8Array | null;
}

/** Palette order: transparent entries first (by alpha), then by count or luminance. */
function paletteForm(rgba: Uint8Array, colours: ColourEntry[], order: 'count' | 'luminance'): Form {
  const lum = (c: ColourEntry): number => 299 * c.r + 587 * c.g + 114 * c.b;
  const entries = [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0;
    const tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.key - y.key;
    return y.count - x.count || x.key - y.key;
  });
  const index = new Map<number, number>(entries.map((c, i) => [c.key, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const full = (((((rgba[d] << 8) | rgba[d + 1]) << 8) | rgba[d + 2]) * 256 + rgba[d + 3]) >>> 0;
    indices[i] = index.get(full) as number;
  }
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}

/** Every exact form an image can take, in screening order. */
function formsOf(rgba: Uint8Array): Form[] {
  const { opaque, grey, colours } = analyse(rgba);
  const forms: Form[] = [];
  if (colours !== null) {
    forms.push(paletteForm(rgba, colours, 'count'));
    forms.push(paletteForm(rgba, colours, 'luminance'));
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let colourType: number;
  let trns: Uint8Array | null = null;
  if (grey) {
    colourType = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    colourType = opaque || key !== null ? 2 : 6;
    if (key !== null) {
      trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
    }
  }
  const bpp = colourType === 0 ? 1 : colourType === 4 ? 2 : colourType === 2 ? 3 : 4;
  forms.push({ colourType, bpp, samples: samplesOf(rgba, colourType), plte: null, trns });
  return forms;
}

// ---------------------------------------------------------------------------
// §3. Filters: the five PNG row filters, the minimum-sum and fewest-pairs
// heuristics, and brute force (each filter weighed by a real zlib run over
// the 32 KiB written before the row).
// ---------------------------------------------------------------------------

function filterRow(type: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array): void {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paethPredictor(a, b, c);
    }
  }
}

/** Sum of a filtered row's bytes read as signed values, absolute. */
function signedSum(row: Uint8Array): number {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

/** How many distinct pairs of neighbouring bytes a filtered row holds. */
function pairsOf(row: Uint8Array, seen: Uint32Array, stamp: number): number {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

type FilterChoice = number | 'minsum' | 'pairs' | 'brute';

const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

/**
 * The raw data of an image of `samples` (height rows of width x bpp samples),
 * each row behind its filter byte, by `choice`: one fixed filter for every
 * row, or per-row minimum-sum, fewest-pairs, or brute force.
 */
function filtered(
  samples: Uint8Array,
  width: number,
  height: number,
  bpp: number,
  choice: FilterChoice,
  raw: Uint8Array = new Uint8Array(height * (width * bpp + 1)),
): Uint8Array {
  const stride = width * bpp;
  const trial: Uint8Array[] = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    trial.push(row);
  }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost: number;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else {
        cost = deflateSync(trial[t], {
          level: BRUTE_LEVEL,
          memLevel: 9,
          ...(before.length === 0 ? {} : { dictionary: before }),
        }).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

/**
 * The filter choices each form is screened with. Brute force is kept only
 * for the channels form: it never wins the palette-by-luminance screen, and
 * skipping it there saves a third of the screen's wall time.
 */
const FILTERS: Record<string, FilterChoice[]> = {
  paletteCount: [0],
  paletteLuminance: [0, 'minsum'],
  channels: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'],
};

const SCREEN = { level: 6, memLevel: 8, strategy: zlibConstants.Z_DEFAULT_STRATEGY };

/** The bytes a form's PLTE and tRNS chunks take in its file. */
function chunkBytes(form: Form): number {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

interface Screened {
  form: Form;
  choice: FilterChoice;
  data: Uint8Array;
  bytes: number;
}

/** The screen's winner: the form + filter choice whose level-6 zlib stream is smallest. */
function screen(rgba: Uint8Array, width: number, height: number): Screened {
  let best: Screened | null = null;
  let spare: Uint8Array | null = null;
  const forms = formsOf(rgba);
  for (let fi = 0; fi < forms.length; fi++) {
    const form = forms[fi];
    const size = height * (width * form.bpp + 1);
    const chunks = chunkBytes(form);
    const choices =
      form.colourType === 3 ? (fi === 0 ? FILTERS.paletteCount : FILTERS.paletteLuminance) : FILTERS.channels;
    for (const choice of choices) {
      const data = filtered(
        form.samples,
        width,
        height,
        form.bpp,
        choice,
        spare !== null && spare.length === size ? spare : new Uint8Array(size),
      );
      spare = null;
      const zlib = deflateSync(data, SCREEN);
      const bytes = zlib.length + chunks;
      if (best === null || bytes < best.bytes) {
        if (best !== null) spare = best.data;
        best = { form, choice, data, bytes };
      } else {
        spare = data;
      }
    }
  }
  return best as Screened;
}

/** The PNG of an image of `form` whose IDAT holds the zlib stream `idat`. */
function pngOfForm(width: number, height: number, form: Form, idat: Uint8Array): Uint8Array {
  const chunks: Array<[string, Uint8Array]> = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------------------------------------------------------------------------
// §4. Final encode: the screen winner's filtered data, re-encoded two ways
// and the smaller kept — the §5 optimal-parse deflate, and zlib level 9
// under a few settings as a safety net. Work budgets are by data size, not
// by the clock, so the two executions always agree.
// ---------------------------------------------------------------------------

/** One zlib level 9 run, as a safety net under the §5 encoder. */
function encodeZlib9(data: Uint8Array): Uint8Array {
  return deflateSync(data, { level: 9, memLevel: 9, strategy: zlibConstants.Z_DEFAULT_STRATEGY });
}

/** Squeeze one decoded image to its smallest PNG. */
function squeeze(image: DecodedImage): Uint8Array {
  const screened = screen(image.rgba, image.width, image.height);
  const { form, data } = screened;
  const small = data.length <= 1_500_000;
  // The screen's level-6 size over the data length measures how
  // compressible the filtered data is. Below 2.5% it has long repeated
  // structure a deep hash chain actually finds (practice i002 +13, i007
  // +22 points at chain 2048 + all lengths); above it the chains saturate
  // (practice i003 +3, i006 +0) and the time is better spent elsewhere.
  const ratio = screened.bytes / data.length;
  const deep = small || ratio < 0.025;
  const optimal = deflateOptimal(data, {
    chainLimit: deep ? 2048 : 768,
    hashBits: 16,
    iterations: 2,
    splitBytes: 65536,
    allLengths: deep,
  });
  const zlib = encodeZlib9(data);
  const idat =
    optimal.length <= zlib.length
      ? optimal
      : new Uint8Array(zlib.buffer, zlib.byteOffset, zlib.length);
  return pngOfForm(image.width, image.height, form, idat);
}

// ---------------------------------------------------------------------------
// §5. Optimal-parse DEFLATE (own implementation, in the manner of zopfli).
//   - hash-chain LZ77 search: longest match + longest short-distance match
//     per position, cached so the parse can be re-decided under a new cost
//     model without re-searching;
//   - shortest-path (DP) parse over the cached matches under a Huffman cost
//     model, iterated twice (fixed Huffman, then Huffman from the first
//     parse); the better estimate is encoded;
//   - greedy block merging from 64 KiB boundaries; per block the cheaper
//     of dynamic and fixed Huffman, with length-limited optimal code
//     lengths (heap Huffman, Shannon + exact Kraft fix when it overflows);
//   - deterministic: fixed work budgets only, no clock, no randomness.
// The stream is a zlib stream (0x78 0x9C header, deflate blocks, Adler-32).
// Optimal-parse DEFLATE encoder (standalone dev copy; integrates into main.ts
// once verified). Pure functions, no I/O. Design: lazy/DP parse over cached
// hash-chain matches with a Huffman cost model, iterated twice (fixed costs,
// then costs from the first parse), greedy block merging, length-limited
// Huffman (package-merge) per block, dynamic/fixed/stored block choice.

// ---------------------------------------------------------------------------
// Bit writer: bits packed LSB-first into bytes.
// ---------------------------------------------------------------------------
class BitWriter {
  constructor(capacity) {
    this.bytes = new Uint8Array(Math.max(1024, capacity));
    this.at = 0;
    this.bit = 0; // bits already used in the current byte
    this.current = 0;
  }
  ensure(n) {
    if (this.at + n > this.bytes.length) {
      const grown = new Uint8Array(Math.max(this.bytes.length * 2, this.at + n));
      grown.set(this.bytes.subarray(0, this.at));
      this.bytes = grown;
    }
  }
  writeBits(value, count) {
    // value's low `count` bits, LSB first.
    while (count > 0) {
      const free = 8 - this.bit;
      const take = count < free ? count : free;
      this.current |= (value & ((1 << take) - 1)) << this.bit;
      value >>>= take;
      count -= take;
      this.bit += take;
      if (this.bit === 8) {
        this.ensure(1);
        this.bytes[this.at++] = this.current;
        this.current = 0;
        this.bit = 0;
      }
    }
  }
  writeCode(code, length) {
    // Huffman codes are written MSB-first (bit-reversed vs the numeric code).
    for (let i = length - 1; i >= 0; i--) this.writeBits((code >>> i) & 1, 1);
  }
  finish() {
    if (this.bit > 0) {
      this.ensure(1);
      this.bytes[this.at++] = this.current;
      this.current = 0;
      this.bit = 0;
    }
    return this.bytes.subarray(0, this.at);
  }
  get length() {
    return this.at * 8 + this.bit;
  }
}

// ---------------------------------------------------------------------------
// Huffman: length-limited optimal code lengths (package-merge), canonical
// code assignment, fixed tables.
// ---------------------------------------------------------------------------

/**
 * Optimal Huffman code lengths, length-limited.
 * 1) Plain heap Huffman; if its longest code fits the limit, it is optimal.
 * 2) Otherwise Shannon lengths (ceil(log2(total/f)), clamped to the limit)
 *    with an exact integer Kraft fix: work in units of 2^-limit so the
 *    Kraft sum is an integer that must equal 2^limit; lengthen the rarest
 *    codeable symbol while the sum is too big, shorten the most frequent
 *    while it is too small. Returns null when no valid code can be built
 *    (caller falls back to the fixed Huffman table).
 */
function huffmanLengths(freqs, limit) {
  const n = freqs.length;
  const lengths = new Array(n).fill(0);
  const symbols = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) symbols.push(i);
  if (symbols.length === 0) return lengths;
  if (symbols.length === 1) {
    lengths[symbols[0]] = 1;
    return lengths;
  }
  // --- heap Huffman (binary heap; n is at most 288) ---
  const heap = symbols.map((s) => ({ f: freqs[s], min: s, sym: s, left: null, right: null }));
  const cmp = (a, b) => (a.f - b.f) || (a.min - b.min);
  const heapPush = (node) => {
    heap.push(node);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (cmp(heap[p], heap[i]) <= 0) break;
      [heap[p], heap[i]] = [heap[i], heap[p]];
      i = p;
    }
  };
  const heapPop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1;
        const r = l + 1;
        let m = i;
        if (l < heap.length && cmp(heap[l], heap[m]) < 0) m = l;
        if (r < heap.length && cmp(heap[r], heap[m]) < 0) m = r;
        if (m === i) break;
        [heap[m], heap[i]] = [heap[i], heap[m]];
        i = m;
      }
    }
    return top;
  };
  // Heapify the initial array (bottom-up).
  for (let i = (heap.length >> 1) - 1; i >= 0; i--) {
    let j = i;
    for (;;) {
      const l = j * 2 + 1;
      const r = l + 1;
      let m = j;
      if (l < heap.length && cmp(heap[l], heap[m]) < 0) m = l;
      if (r < heap.length && cmp(heap[r], heap[m]) < 0) m = r;
      if (m === j) break;
      [heap[m], heap[j]] = [heap[j], heap[m]];
      j = m;
    }
  }
  let nodes = heap;
  while (nodes.length > 1) {
    const a = heapPop();
    const b = heapPop();
    heapPush({ f: a.f + b.f, min: Math.min(a.min, b.min), sym: -1, left: a, right: b });
  }
  const walk = (node, depth) => {
    if (node.sym >= 0) lengths[node.sym] = depth;
    else {
      walk(node.left, depth + 1);
      walk(node.right, depth + 1);
    }
  };
  walk(nodes[0], 0);
  if (Math.max(...lengths) <= limit) return lengths;
  // --- Shannon lengths + exact Kraft fix ---
  const total = freqs.reduce((a, b) => a + b, 0);
  const sh = new Array(n).fill(0);
  for (const s of symbols) {
    sh[s] = Math.min(limit, Math.max(1, Math.ceil(Math.log2(total / freqs[s]))));
  }
  const target = 1 << limit;
  let kraft = 0;
  for (const s of symbols) kraft += 1 << (limit - sh[s]);
  // Exact Kraft fix in integer units (2^-limit): the sum must equal 2^limit.
  // Lengthening symbol s by 1 removes 2^(limit-l-1) units; shortening it by 1
  // adds 2^(limit-l). A step is only ever taken when it does not overshoot
  // what is left to fix, so the remaining gap shrinks by at least 1 each
  // time and the loop must terminate. (A step always exists while a code is
  // possible: the gap is divisible by the smallest available step.) Among
  // the fitting steps take the cheapest per unit, freq/step.
  let guard = 0;
  while (kraft !== target && guard++ < 100000) {
    if (kraft > target) {
      const excess = kraft - target;
      let pick = -1;
      let pickRatio = Infinity;
      for (const s of symbols) {
        if (sh[s] >= limit) continue;
        const step = 1 << (limit - sh[s] - 1);
        if (step > excess) continue;
        const ratio = freqs[s] / step;
        if (ratio < pickRatio) {
          pickRatio = ratio;
          pick = s;
        }
      }
      if (pick < 0) return null;
      kraft -= 1 << (limit - sh[pick] - 1);
      sh[pick]++;
    } else {
      const gap = target - kraft;
      let pick = -1;
      let pickRatio = Infinity;
      for (const s of symbols) {
        if (sh[s] <= 1) continue;
        const step = 1 << (limit - sh[s]);
        if (step > gap) continue;
        const ratio = freqs[s] / step;
        if (ratio < pickRatio) {
          pickRatio = ratio;
          pick = s;
        }
      }
      if (pick < 0) return null;
      kraft += 1 << (limit - sh[pick]);
      sh[pick]--;
    }
  }
  if (kraft !== target) return null;
  return sh;
}

/** Canonical Huffman codes from lengths: { codes, lengths } (codes[s] is the code value). */
function canonicalCodes(lengths) {
  const maxLen = Math.max(0, ...lengths);
  const blCount = new Array(maxLen + 1).fill(0);
  for (const l of lengths) if (l > 0) blCount[l]++;
  const nextCode = new Array(maxLen + 1).fill(0);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Array(lengths.length).fill(0);
  for (let s = 0; s < lengths.length; s++) {
    const l = lengths[s];
    if (l > 0) codes[s] = nextCode[l]++;
  }
  return { codes, lengths, maxLen };
}

/** Kraft sum check: sum of 2^-length over used symbols (1.0 = complete code). */
function kraftSum(lengths) {
  let sum = 0;
  for (const l of lengths) if (l > 0) sum += 2 ** -l;
  return sum;
}

/** Cost in bits of encoding `freqs` with code `lengths` (sum freq * length). */
function huffmanCost(freqs, lengths) {
  let cost = 0;
  for (let i = 0; i < freqs.length; i++) cost += freqs[i] * lengths[i];
  return cost;
}

// Fixed Huffman tables (DEFLATE §3.2.6).
const FIXED_LIT_LENGTHS = (() => {
  const l = new Array(288).fill(8);
  for (let i = 144; i < 256; i++) l[i] = 9;
  for (let i = 256; i < 280; i++) l[i] = 7;
  return l;
})();
const FIXED_DIST_LENGTHS = new Array(30).fill(5);

// DEFLATE length codes 257..285: [base length, extra bits].
const LENGTH_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LENGTH_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
// DEFLATE distance codes 0..29: [base distance, extra bits].
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

/** Length code index (0..28) + extra value for a match length 3..258. */
function lengthCodeOf(len) {
  // Binary search the largest base <= len (last entry is 258 exactly).
  let lo = 0;
  let hi = LENGTH_BASE.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (LENGTH_BASE[mid] <= len) lo = mid;
    else hi = mid - 1;
  }
  return { code: 257 + lo, extraBits: LENGTH_EXTRA[lo], extra: len - LENGTH_BASE[lo] };
}

/** Distance code index (0..29) + extra value for a distance 1..32768. */
function distCodeOf(dist) {
  let lo = 0;
  let hi = DIST_BASE.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (DIST_BASE[mid] <= dist) lo = mid;
    else hi = mid - 1;
  }
  return { code: lo, extraBits: DIST_EXTRA[lo], extra: dist - DIST_BASE[lo] };
}

/** The length-code boundaries: lengths where the length symbol changes (plus 258). */
const LENGTH_BOUNDARIES = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];

// ---------------------------------------------------------------------------
// Dynamic block header: RLE of the code lengths, code-length code.
// ---------------------------------------------------------------------------

/** Border order in which the 19 code-length-code lengths are written. */
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/**
 * RLE-encode a run of code lengths into [symbol, extraBits, extraValue]:
 * 16 repeats the previous length 3-6 times, 17 repeats 0 for 3-10, 18 for 11-138.
 */
function rleLengths(lengths) {
  const out = [];
  let i = 0;
  const n = lengths.length;
  while (i < n) {
    const v = lengths[i];
    let run = 1;
    while (i + run < n && lengths[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) {
        const take = Math.min(r, 138);
        out.push([18, 7, take - 11]);
        r -= take;
      }
      if (r >= 3) {
        out.push([17, 3, r - 3]);
        r = 0;
      }
      while (r-- > 0) out.push([0, 0, 0]);
    } else {
      out.push([v, 0, 0]);
      let r = run - 1;
      while (r >= 3) {
        const take = Math.min(r, 6);
        out.push([16, 2, take - 3]);
        r -= take;
      }
      while (r-- > 0) out.push([v, 0, 0]);
    }
    i += run;
  }
  return out;
}

/** Trimmed HLIT/HDIST for a pair of length arrays (lit 0..287, dist 0..29). */
function trimmedCounts(litLengths, distLengths) {
  let hlit = 257;
  for (let i = 285; i >= 257; i--) {
    if (litLengths[i] > 0) {
      hlit = i + 1;
      break;
    }
  }
  let hdist = 1;
  for (let i = 29; i >= 1; i--) {
    if (distLengths[i] > 0) {
      hdist = i + 1;
      break;
    }
  }
  return { hlit, hdist };
}

/** Bits a dynamic header costs for these length arrays (no tokens). */
function dynamicHeaderBits(litLengths, distLengths) {
  const { hlit, hdist } = trimmedCounts(litLengths, distLengths);
  const seq = litLengths.slice(0, hlit).concat(distLengths.slice(0, hdist));
  const rle = rleLengths(seq);
  const clFreq = new Array(19).fill(0);
  for (const [sym] of rle) clFreq[sym]++;
  const clLengths = huffmanLengths(clFreq, 7) || new Array(19).fill(0);
  let hclen = 4;
  for (let i = 18; i >= 4; i--) {
    if (clLengths[CL_ORDER[i]] > 0) {
      hclen = i + 1;
      break;
    }
  }
  let bits = 5 + 5 + 4 + 3 * hclen;
  for (const [sym, eb] of rle) bits += clLengths[sym] + eb;
  return bits;
}

/** Write a dynamic header (HLIT/HDIST/HCLEN, code-length lengths, RLE). */
function writeDynamicHeader(w, litLengths, distLengths) {
  const { hlit, hdist } = trimmedCounts(litLengths, distLengths);
  const seq = litLengths.slice(0, hlit).concat(distLengths.slice(0, hdist));
  const rle = rleLengths(seq);
  const clFreq = new Array(19).fill(0);
  for (const [sym] of rle) clFreq[sym]++;
  const clLengths = huffmanLengths(clFreq, 7) || new Array(19).fill(0);
  let hclen = 4;
  for (let i = 18; i >= 4; i--) {
    if (clLengths[CL_ORDER[i]] > 0) {
      hclen = i + 1;
      break;
    }
  }
  const clCodes = canonicalCodes(clLengths);
  w.writeBits(hlit - 257, 5);
  w.writeBits(hdist - 1, 5);
  w.writeBits(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) w.writeBits(clLengths[CL_ORDER[i]], 3);
  for (const [sym, eb, ev] of rle) {
    w.writeCode(clCodes.codes[sym], clLengths[sym]);
    if (eb > 0) w.writeBits(ev, eb);
  }
}

// ---------------------------------------------------------------------------
// Tokens: parallel arrays. isMatch 0 = literal (a = byte), 1 = match
// (a = length, b = distance). pos = input offset where the token starts.
// ---------------------------------------------------------------------------

class Tokens {
  constructor(capacity) {
    this.isMatch = new Uint8Array(capacity);
    this.a = new Uint16Array(capacity);
    this.b = new Uint16Array(capacity);
    this.pos = new Int32Array(capacity);
    this.count = 0;
  }
  literal(byte, pos) {
    const i = this.count++;
    this.isMatch[i] = 0;
    this.a[i] = byte;
    this.b[i] = 0;
    this.pos[i] = pos;
  }
  match(len, dist, pos) {
    const i = this.count++;
    this.isMatch[i] = 1;
    this.a[i] = len;
    this.b[i] = dist;
    this.pos[i] = pos;
  }
}

/** Literal/length + distance frequencies of tokens[start, end). */
function tokenFreqs(tokens, start, end) {
  const litFreq = new Array(288).fill(0);
  const distFreq = new Array(30).fill(0);
  for (let i = start; i < end; i++) {
    if (tokens.isMatch[i] === 0) {
      litFreq[tokens.a[i]]++;
    } else {
      litFreq[257 + lengthCodeOf(tokens.a[i]).code - 257]++;
      distFreq[distCodeOf(tokens.b[i]).code]++;
    }
  }
  return { litFreq, distFreq };
}

/**
 * Cheapest way to write tokens[start, end): dynamic or fixed Huffman.
 * Returns { cost (bits), dynamic, litLengths, distLengths }.
 */
function blockPlan(tokens, start, end) {
  const { litFreq, distFreq } = tokenFreqs(tokens, start, end);
  const lf = litFreq.slice();
  lf[256]++; // end-of-block
  const ll = huffmanLengths(lf, 15);
  const dl = huffmanLengths(distFreq, 15);
  let dynamic = null;
  if (ll !== null && dl !== null) {
    const cost = dynamicHeaderBits(ll, dl) + huffmanCost(lf, ll) + huffmanCost(distFreq, dl);
    dynamic = { cost, litLengths: ll, distLengths: dl };
  }
  const fixedCost = huffmanCost(lf, FIXED_LIT_LENGTHS) + huffmanCost(distFreq, FIXED_DIST_LENGTHS);
  if (dynamic !== null && dynamic.cost <= fixedCost) {
    return { cost: dynamic.cost, dynamic: true, litLengths: dynamic.litLengths, distLengths: dynamic.distLengths };
  }
  return { cost: fixedCost, dynamic: false, litLengths: FIXED_LIT_LENGTHS, distLengths: FIXED_DIST_LENGTHS };
}

/** Write tokens[start, end) as one block (dynamic or fixed by its plan). */
function writeBlock(w, tokens, start, end, isFinal, plan) {
  w.writeBits(isFinal ? 1 : 0, 1);
  const litCodes = canonicalCodes(plan.litLengths);
  const distCodes = canonicalCodes(plan.distLengths);
  if (plan.dynamic) {
    w.writeBits(2, 2); // BTYPE 10 = dynamic
    writeDynamicHeader(w, plan.litLengths, plan.distLengths);
  } else {
    w.writeBits(1, 2); // BTYPE 01 = fixed
  }
  for (let i = start; i < end; i++) {
    if (tokens.isMatch[i] === 0) {
      const b = tokens.a[i];
      w.writeCode(litCodes.codes[b], plan.litLengths[b]);
    } else {
      const lc = lengthCodeOf(tokens.a[i]);
      w.writeCode(litCodes.codes[lc.code], plan.litLengths[lc.code]);
      if (lc.extraBits > 0) w.writeBits(lc.extra, lc.extraBits);
      const dc = distCodeOf(tokens.b[i]);
      w.writeCode(distCodes.codes[dc.code], plan.distLengths[dc.code]);
      if (dc.extraBits > 0) w.writeBits(dc.extra, dc.extraBits);
    }
  }
  w.writeCode(litCodes.codes[256], plan.litLengths[256]); // end of block
}

// ---------------------------------------------------------------------------
// LZ77 match finding: hash chains over 3-byte sequences.
// For every position the longest match and the longest short-distance
// (<= 2048) match are cached, so the parse can be re-decided under a new
// cost model without re-searching.
// ---------------------------------------------------------------------------

let HASH_BITS = 15;
let HASH_SIZE = 1 << HASH_BITS;
let HASH_MASK = HASH_SIZE - 1;
const MAX_DIST = 32768;
const MAX_MATCH = 258;
const SHORT_DIST = 2048;

function hash3(data, i) {
  const v = (data[i] << 16) | (data[i + 1] << 8) | data[i + 2];
  return (Math.imul(v, 2654435761) >>> (32 - HASH_BITS)) & HASH_MASK;
}

function findMatches(data, chainLimit, hashBits = 15) {
  if (hashBits !== HASH_BITS) {
    HASH_BITS = hashBits;
    HASH_SIZE = 1 << HASH_BITS;
    HASH_MASK = HASH_SIZE - 1;
  }
  const n = data.length;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const len1 = new Uint16Array(n);
  const dist1 = new Uint16Array(n);
  const len2 = new Uint16Array(n);
  const dist2 = new Uint16Array(n);
  for (let i = 0; i + 2 < n; i++) {
    const h = hash3(data, i);
    let cand = head[h];
    let bestLen = 0;
    let bestDist = 0;
    let bestShortLen = 0;
    let bestShortDist = 0;
    let remaining = chainLimit;
    const maxLenHere = Math.min(MAX_MATCH, n - i);
    while (cand >= 0 && remaining-- > 0) {
      const dist = i - cand;
      if (dist > MAX_DIST) break; // chain is newest-first, so distances only grow
      // A candidate only matters if it beats the best match of its class:
      // the overall best for any distance, the short best for dist <= 2048.
      // To beat a length L it must match the byte at offset L.
      const need = dist <= SHORT_DIST ? bestShortLen : bestLen;
      if (need > 0) {
        if (need >= maxLenHere) {
          cand = prev[cand];
          continue;
        }
        if (data[cand + need] !== data[i + need]) {
          cand = prev[cand];
          continue;
        }
      }
      let l = 0;
      while (l < maxLenHere && data[cand + l] === data[i + l]) l++;
      if (l >= 3) {
        if (l > bestLen) {
          bestLen = l;
          bestDist = dist;
          // A good match shortens the search, gently: a far longer match
          // deeper in the chain is still worth a look.
          if (l >= 128) remaining = Math.min(remaining, chainLimit >> 4);
          else if (l >= 32) remaining = Math.min(remaining, chainLimit >> 2);
        }
        if (dist <= SHORT_DIST && l > bestShortLen) {
          bestShortLen = l;
          bestShortDist = dist;
        }
        if (bestLen >= maxLenHere && bestShortLen >= maxLenHere) break;
      }
      cand = prev[cand];
    }
    len1[i] = bestLen;
    dist1[i] = bestDist;
    len2[i] = bestShortLen;
    dist2[i] = bestShortDist;
    prev[i] = head[h];
    head[h] = i;
  }
  return { len1, dist1, len2, dist2 };
}

// ---------------------------------------------------------------------------
// Cost model: per-symbol bit costs from a pair of Huffman length arrays.
// ---------------------------------------------------------------------------

function costModel(litLengths, distLengths) {
  const litCost = new Float64Array(256);
  for (let b = 0; b < 256; b++) litCost[b] = litLengths[b];
  const lenCost = new Float64Array(MAX_MATCH + 1);
  for (let l = 3; l <= MAX_MATCH; l++) {
    const lc = lengthCodeOf(l);
    lenCost[l] = litLengths[lc.code] + lc.extraBits;
  }
  const distCost = new Float64Array(MAX_DIST + 1);
  for (let d = 1; d <= MAX_DIST; d++) {
    const dc = distCodeOf(d);
    distCost[d] = distLengths[dc.code] + dc.extraBits;
  }
  return { litCost, lenCost, distCost };
}

const FIXED_COSTS = costModel(FIXED_LIT_LENGTHS, FIXED_DIST_LENGTHS);

/** Is `len` a length-code boundary (a length where the symbol changes)? */
const IS_BOUNDARY = (() => {
  const b = new Uint8Array(MAX_MATCH + 1);
  for (const x of LENGTH_BOUNDARIES) b[x] = 1;
  return b;
})();

// ---------------------------------------------------------------------------
// DP parse: cheapest path over the cached matches under a cost model.
// from[j]: 0 = literal at j-1; otherwise (len << 16) | dist for a match
// ending at j.
// ---------------------------------------------------------------------------

function parseDP(data, matches, costs, allLengths = false) {
  const n = data.length;
  const dp = new Float64Array(n + 1).fill(Infinity);
  const from = new Int32Array(n + 1);
  dp[0] = 0;
  const { litCost, lenCost, distCost } = costs;
  for (let i = 0; i < n; i++) {
    const base = dp[i];
    if (base === Infinity) continue;
    const lit = base + litCost[data[i]];
    if (lit < dp[i + 1]) {
      dp[i + 1] = lit;
      from[i + 1] = 0;
    }
    for (let m = 0; m < 2; m++) {
      const L = m === 0 ? matches.len1[i] : matches.len2[i];
      const D = m === 0 ? matches.dist1[i] : matches.dist2[i];
      if (L < 3 || (m === 1 && D === matches.dist1[i] && L <= matches.len1[i])) continue;
      const dc = distCost[D];
      if (allLengths) {
        for (let b = 3; b <= L; b++) {
          const c = base + lenCost[b] + dc;
          if (c < dp[i + b]) {
            dp[i + b] = c;
            from[i + b] = (b << 16) | D;
          }
        }
      } else {
        for (const b of LENGTH_BOUNDARIES) {
          if (b > L) break;
          const c = base + lenCost[b] + dc;
          if (c < dp[i + b]) {
            dp[i + b] = c;
            from[i + b] = (b << 16) | D;
          }
        }
        if (!IS_BOUNDARY[L]) {
          const c = base + lenCost[L] + dc;
          if (c < dp[i + L]) {
            dp[i + L] = c;
            from[i + L] = (L << 16) | D;
          }
        }
      }
    }
  }
  // Reconstruct tokens, walking back from n.
  const tokens = new Tokens(n);
  const rev = [];
  let j = n;
  while (j > 0) {
    const f = from[j];
    if (f === 0) {
      rev.push([0, data[j - 1], 0, j - 1]);
      j -= 1;
    } else {
      const len = f >>> 16;
      const dist = f & 0xffff;
      rev.push([1, len, dist, j - len]);
      j -= len;
    }
  }
  for (let k = rev.length - 1; k >= 0; k--) {
    const [isMatch, a, b, pos] = rev[k];
    if (isMatch === 0) tokens.literal(a, pos);
    else tokens.match(a, b, pos);
  }
  return tokens;
}

/** Extra bits a token stream's matches carry (length + distance extras). */
function matchExtraBits(tokens) {
  let bits = 0;
  for (let i = 0; i < tokens.count; i++) {
    if (tokens.isMatch[i]) {
      bits += LENGTH_EXTRA[lengthCodeOf(tokens.a[i]).code - 257];
      bits += DIST_EXTRA[distCodeOf(tokens.b[i]).code];
    }
  }
  return bits;
}

/** Estimated bits of a token stream under one Huffman pair (single block). */
function estimateTokens(tokens, litLengths, distLengths) {
  const { litFreq, distFreq } = tokenFreqs(tokens, 0, tokens.count);
  const lf = litFreq.slice();
  lf[256]++;
  return (
    dynamicHeaderBits(litLengths, distLengths) +
    huffmanCost(lf, litLengths) +
    huffmanCost(distFreq, distLengths) +
    matchExtraBits(tokens)
  );
}

/** Frequencies of a token stream as length arrays (for the next cost model). */
function lengthsOfTokens(tokens) {
  const { litFreq, distFreq } = tokenFreqs(tokens, 0, tokens.count);
  const lf = litFreq.slice();
  lf[256]++;
  return {
    litLengths: huffmanLengths(lf, 15) || FIXED_LIT_LENGTHS,
    distLengths: huffmanLengths(distFreq, 15) || FIXED_DIST_LENGTHS,
  };
}

// ---------------------------------------------------------------------------
// Block splitting: start at 64 KiB input boundaries, then greedily merge
// adjacent blocks while the merged block is no more expensive.
// ---------------------------------------------------------------------------

const SPLIT_BYTES = 65536;

function splitBlocks(tokens, splitBytes = SPLIT_BYTES) {
  const blocks = [];
  let start = 0;
  for (let i = 1; i < tokens.count; i++) {
    if (tokens.pos[i] - tokens.pos[start] >= splitBytes) {
      blocks.push({ start, end: i });
      start = i;
    }
  }
  blocks.push({ start, end: tokens.count });
  const plans = blocks.map((b) => blockPlan(tokens, b.start, b.end));
  let merged = true;
  let passes = 0;
  while (merged && passes++ < 8) {
    merged = false;
    for (let i = 0; i + 1 < blocks.length; i++) {
      const joined = blockPlan(tokens, blocks[i].start, blocks[i + 1].end);
      if (joined.cost <= plans[i].cost + plans[i + 1].cost) {
        blocks.splice(i, 2, { start: blocks[i].start, end: blocks[i + 1].end });
        plans.splice(i, 2, joined);
        merged = true;
      }
    }
  }
  return blocks.map((b, i) => ({ ...b, plan: plans[i] }));
}

// ---------------------------------------------------------------------------
// Entry: optimal-parse deflate of `data` as a whole zlib stream.
// ---------------------------------------------------------------------------

/**
 * Deflate `data` with optimal parsing. Two cost models are tried (fixed
 * Huffman, then Huffman from the first parse) and the better estimate is
 * encoded. Returns a zlib stream (header + deflate blocks + Adler-32).
 */
function deflateOptimal(data, options = {}) {
  const chainLimit = options.chainLimit ?? 128;
  const hashBits = options.hashBits ?? 15;
  const iterations = options.iterations ?? 2;
  const splitBytes = options.splitBytes ?? SPLIT_BYTES;
  const allLengths = options.allLengths ?? false;
  const matches = findMatches(data, chainLimit, hashBits);
  let tokens = parseDP(data, matches, FIXED_COSTS, allLengths);
  let lengths = lengthsOfTokens(tokens);
  let est = estimateTokens(tokens, lengths.litLengths, lengths.distLengths);
  let best = { tokens, est };
  for (let it = 1; it < iterations; it++) {
    const costs = costModel(lengths.litLengths, lengths.distLengths);
    const t = parseDP(data, matches, costs, allLengths);
    const l = lengthsOfTokens(t);
    const e = estimateTokens(t, l.litLengths, l.distLengths);
    if (e < best.est) best = { tokens: t, est: e };
    tokens = t;
    lengths = l;
    est = e;
  }
  tokens = best.tokens;
  const blocks = splitBlocks(tokens, splitBytes);
  const w = new BitWriter(data.length);
  w.writeBits(0x78, 8);
  w.writeBits(0x9c, 8);
  blocks.forEach((block, i) => {
    writeBlock(w, tokens, block.start, block.end, i === blocks.length - 1, block.plan);
  });
  const body = w.finish();
  const out = new Uint8Array(body.length + 4);
  out.set(body, 0);
  new DataView(out.buffer).setUint32(body.length, adler32(data));
  return out;
}



// ---------------------------------------------------------------------------
// §6. Driver: every instance under /input/<id>/image.png to /output/<id>/.
// (Last, so every §5 table is initialised before the first image is read.)
// ---------------------------------------------------------------------------

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(INPUT_DIR).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(INPUT_DIR, id, 'image.png'))));
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'image.png'), squeeze(image));
}
