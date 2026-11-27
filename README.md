# PNG Squeezer

Entry for make.fun's **Squeeze screenshots into the smallest PNG, 27 November 2026**
([png-squeeze-01-run-20261127](https://make.fun/bounty/png-squeeze-01-run-20261127)).

One program (`main.ts`, Node 22, no installs) answers 8 screenshots of 1280x720
RGBA and writes each one back as the smallest lossless PNG it can, inside a
60-second wall for the whole set, deterministically.

## How it works

1. **Decode** the stored PNG to RGBA.
2. **Analyse** the image (opaque? grey? at most 256 colours? one transparent key?).
3. **Screen** every exact form it can take — palette by count / by luminance,
   grey, grey+alpha, RGB, RGBA, tRNS key — under every filter choice (fixed
   filters, minimum-sum, fewest-pairs, brute force by real zlib cost), weighed
   by a zlib level 6 stream plus PLTE/tRNS chunk bytes, and keep the smallest.
4. **Re-encode** the winner's filtered data with an optimal-parse DEFLATE
   written from scratch, in the manner of zopfli: hash-chain LZ77 search
   (longest match + longest short-distance match per position, cached),
   shortest-path parse under a Huffman cost model iterated twice, greedy block
   merging from 64 KiB boundaries, length-limited optimal Huffman codes per
   block (dynamic or fixed, whichever is smaller). A single zlib level 9 run
   stands by as a safety net; the smaller stream wins.
5. **Write** a strict PNG: only IHDR, PLTE, tRNS, IDAT, IEND, bit depth 8.

## Practice set score (kit `grade-local`, process driver)

**740,684** of 1,000,000 — house baseline `fixed-paeth 1.0.0` scores 420,399
on the same set. Per instance: i001 750, i002 740, i003 721, i004 740,
i005 780, i006 718, i007 717, i008 759. Single run ~44 s locally (wall: 60 s);
both executions reproduce byte for byte.
