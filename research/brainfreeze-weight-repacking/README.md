# Two copies of one model

**A storage experiment on Riley Leff’s Brainfreeze v1.0, December 2026.**
Jaime Nistal with OpenAI Codex. See the [credits](NOTICE.md) and
[upstream notices](UPSTREAM-NOTICE.md).

Can changing only the way a fixed model is stored save enough space for
a one-percent reduction? In this experiment the two files together shrink
by **104,946 bytes** after paying for both larger loaders. The experiment
keeps the original compressed text. It measures file sizes and exact model
recovery. There is no new end-to-end compression score or prize claim.

## What was measured

[Brainfreeze v1.0](https://github.com/RileyLeff/cmix-neif-brainfreeze/releases/tag/v1.0)
stores a copy of the same model in the compression program and the
self-extracting archive. Both copies count toward the
[Hutter Prize size measure](https://www.hutter1.net/prize/hrules.htm).
We reproduce the original compressor byte for byte from source. We first
reconstruct the entire released archive from its decoder, model, compressed
payload and size fields. That control must also agree byte for byte. Then
we repeat the assembly with a new storage format and the original payload.

| File | Release, bytes | Fixed payload, bytes | Change |
| --- | ---: | ---: | ---: |
| Compression program | 3,511,503 | 3,459,015 | −52,488 |
| Archive | 88,866,386 | 88,813,928 | −52,458 |
| Extra arguments | 0 | 0 | 0 |
| **Total** | **92,377,889** | **92,272,943** | **−104,946** |

The weight block goes from 3,223,848 to 3,165,646 bytes. The compression
program grows by 5,714 bytes outside this block. The archive’s decoder
grows by 5,744. The balance is `2 × 58,202 − 5,714 − 5,744 = 104,946`.
The compressor’s hints, ordering data and trailer size stay fixed. The
archive carries the same 85,467,995-byte payload, including the five-byte
length field, and an eight-byte trailer. See the [component sizes and
SHA-256 digests](receipts/paired.json).

One percent below **this reference** would require at most
`floor(92,377,889 × 99 / 100) = 91,454,110` bytes, leaving 818,833 bytes
to find. The comparison fixes a historical reference. A competition
threshold depends on the judges’ actual sequence of accepted entries.

## Model recovery

The format `BFWCP001` changes the coding of the quantized weights and
auxiliary arrays. For each coded block the encoder chooses among four
reversible orders. Earlier decoded values give the reader context for
estimating the next magnitude and sign. Both ends make the same
prediction before the next value is read. The stream pays for the 776
calibration bytes and the 266 order choices. The two helper files here
supply the encoder. The integrated loader gets those choices from the
stream itself.

The [bridge](weight-codec/bridge.py) adapts the upstream descriptor
reader and repacker. Two checks separate byte recovery from tensor
recovery. First, the original `BFSGA002` representation must be reproduced
exactly. Second, the direct loader must emit the same 597 tensor records
as the original loader. The 43,058,716-byte comparison includes record
metadata and generated tables. That comparison size is neither the
serialized model size nor the amount of trainable state.

The unchanged payload isolates the cost of the new representation. Even
identical tensors do not establish that a fresh compression run will
produce identical bytes on every input, that extraction will recover
`enwik9` or that either program will meet the time and memory limits.
Those questions require new end-to-end runs.

## Reproduce the comparison

Use a fresh copy of this directory on x86-64 Linux with x86-64-v3 support.
The small model tests use GNU Make 4.3 or later, `/usr/bin/time`, GCC with C++17, GNU coreutils,
Git and Python 3.11 or later. The reference run used GCC 14.2 and Python
3.13. Full program builds also use Docker and the upstream compiler
environment. Run the commands from this directory. The programs downloaded
from the release are comparison data only.

```sh
sha256sum --quiet -c SOURCES.sha256
input=$(mktemp -d)
base=https://github.com/RileyLeff/cmix-neif-brainfreeze/releases/download/v1.0
curl -fL "$base/comp9" -o "$input/comp9"
curl -fL "$base/archive9" -o "$input/archive9"
git clone https://github.com/RileyLeff/cmix-neif-brainfreeze.git "$input/source"
bash prepare.sh "$input/source" "$input/comp9" "$input/archive9"
```

The script checks file digests, extracts
[the precise source revision](https://github.com/RileyLeff/cmix-neif-brainfreeze/tree/d793f0b97684193c74e43c39b58636a5fb874191),
builds local test programs, checks both model comparisons and stages two
source trees. This revision is later than the v1.0 release tag. The
differences are `README.md`, `environment.txt` and the newly supplied
`train/repack_bfsga002.py`. The Makefile checks the hash of this last file,
the source for the reconstruction in [legacy.h](weight-codec/legacy.h).
A checkout containing only the release tag lacks this repacker.
For the model comparison alone, run `python3 -B inventory.py` after
`prepare.sh` and stop there. This checks the [record inventory](receipts/records.json).
Each row contains the loader slot, canonical name, numeric type, shape,
number of decoded value bytes and SHA-256 digest of those bytes. The dump
uses one byte per decoded signed weight, even for four-bit source values.

The two optional commands below independently regenerate the row choices
and the small calibration file using the original model. Floating-point
optimization may vary across compilers and processors. Both commands
compare the generated bytes with the inputs used for this edition.

```sh
make -C weight-codec -j1 fit-order
make -C weight-codec -j1 train
```

For the full measurement, supply a public CA certificate bundle to
bootstrap package retrieval in the build image. The example uses Debian’s
default path. The image includes an Ubuntu snapshot and checks the package
versions using the upstream installer. Both program builds then run
without network access.

```sh
cp /etc/ssl/certs/ca-certificates.crt matched/pin/mozilla.crt
docker build -t nistal-brainfreeze:toolchain-20260927 matched/pin
bash matched/tools/build.sh stock
bash matched/tools/build.sh wc
python3 -B matched/tools/account.py wc --write-fixed-payload-test
python3 -B verify.py
```

For a second implementation of the byte accounting, run
`python3 -B independent/check.py`. The [separate audit](independent/AUDIT.md)
describes its coverage and an additional compressed packet prefix check.

The main verifier checks the two measured files against the reference
receipt and compares the payload bytes directly. Keep the output in the
scratch copy. The assembly under `matched/build/wc/fixed-payload/` is
only for the size comparison. Reproducing it does not require the billion
bytes of Wikipedia text. Do not treat it as a new compression submission.
