# A second check of the fixed-payload measurement

[The Python checker](check.py) reads the files as data. It derives the
sizes from the actual byte ranges and compares its results with the
[receipt](../receipts/paired.json) last. OpenAI Codex wrote this second
implementation for Jaime Nistal’s experiment. It supplies a separate
calculation within the project, without external peer review.

After the [full build and assembly](../README.md#reproduce-the-comparison),
run from the kit root with Python 3.11 or later.

```sh
python3 -B independent/check.py
```

| Bytes | Brainfreeze v1.0 | Fixed payload |
| --- | ---: | ---: |
| Packed compressor code | 201,157 | 206,871 |
| Dictionary hints and article order | 45,784 + 40,702 | 45,784 + 40,702 |
| Compressor model and trailer | 3,223,848 + 12 | 3,165,646 + 12 |
| Packed archive decoder | 174,535 | 180,279 |
| Archive model and trailer | 3,223,848 + 8 | 3,165,646 + 8 |
| Compressed packet, including its five-byte header | 85,467,995 | 85,467,995 |
| Extra arguments | 0 | 0 |
| **Total** | **92,377,889** | **92,272,943** |

The two models save 116,404 bytes. The extra code costs 11,458.
The net saving is **104,946 bytes**, leaving **818,833 bytes** to a
hypothetical one-percent reduction from this release.

All 597 saved tensor records agree byte for byte. Of 43,058,716 bytes,
6,794 describe the records and 33,554,432 belong to two generated rotary
tables. The checker separately reads the first 583 descriptors, 1,078
legacy coefficient bytes, 82,557 auxiliary values and all 776 calibration
bytes from the new representation. It verifies the first of 266 two-bit
traversal choices. Later choices are interleaved with coded weights.
The checker stops before decoding those weights.

## A separate prefix observation

A separate run started with the new compression program and the original
billion-byte `enwik9` file in an empty work directory. We stopped it at a
local scratch-write budget. We recovered the 2,097,152 bytes flushed so far,
including the five-byte packet header, and compared the whole prefix directly
to the corresponding part of the original archive. Both had this SHA-256 digest.

```text
aa998cc2eda7531b182cbec2631e10bde9ec9164badbfcb6c6908bba9849cde7
```

To reproduce the reference digest alone, supply the original
[release archive](https://github.com/RileyLeff/cmix-neif-brainfreeze/releases/tag/v1.0).
The packet starts at zero-based offset 3,398,383.

```sh
python3 -B independent/check.py --reference-archive path/to/archive9 --prefix-bytes 2097152
```

The [prefix receipt](../receipts/prefix.json) records the inputs and the
comparison. This source kit omits the packet itself. If you have a fresh raw
packet, add `--packet path/to/packet` to compare the actual bytes. Start
at the packet header, before the arithmetic-coded data, and omit any
decoder and model that precede it in a finished archive. The assembled
archive in the size experiment would give a trivial match because it copies
the packet by construction.

The [earlier control trace](https://github.com/n1stal/brainfreeze-compression-study/blob/777d8d5181e3e06701e17c97fccd930e4a53c015/evidence/traces/emitted.csv)
had already emitted more than this prefix at the start of the redirect
comparison. The prefix does not validate later article predictions. A
separate extraction attempt ended with signal 9 under a 4,700 MiB memory
cap. Full recovery, resource compliance and a prize score remain unverified.
