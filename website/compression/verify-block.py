"""Reproduce the 2026-12-20 boundary check, independent of the model trials.

Pass the headerless 501,062,281-byte transformed enwik9 stream at the
arithmetic-coder input. Brainfreeze's training dump has six extra bytes.
For the marker and reset rule see Riley Leff's cmix-neif-brainfreeze at
d793f0b97684193c74e43c39b58636a5fb874191, src/author_block.h (kAnker),
src/redirect_table.h (redirect_block) and src/runner.cpp (OnFirstArticle).
"""

import argparse
import hashlib
from pathlib import Path

SHA256 = "c35d3073eeba70f22a2e08a50202b53eb95466e3e9f1f2702f6f9b3f96fd8718"
START = 15_282_095
END = 18_000_000
MARKER = bytes.fromhex("20 20 4c 2f df 98 4e 0a")
PAGES = 71_148


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stream", type=Path)
    path = parser.parse_args().stream
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != SHA256:
            raise SystemExit("Expected the pinned headerless Brainfreeze stream")
        stream.seek(START)
        prefix = stream.read(20_000_000 - START)
    complete = prefix.count(MARKER, 0, END - START)
    offset = 0
    for _ in range(PAGES):
        offset = prefix.index(MARKER, offset) + len(MARKER)
    boundary = START + offset
    print(f"{complete:,} complete pages at offset {END:,}")
    print(f"Page {PAGES:,} ends at exclusive offset {boundary:,}")
    if (complete, boundary) != (53_706, 18_932_807):
        raise SystemExit("Unexpected page boundaries")
    print(f"All {END - START:,} measured bytes are in the redirect block.")


if __name__ == "__main__":
    main()
