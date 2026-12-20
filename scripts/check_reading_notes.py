#!/usr/bin/env python3
"""Check reader citations and optionally reproduce physical-page anchors offline.

No TeX is executed here. Use --stage to copy the relevant published sources
to an empty directory for a separate offline build. See website/data/README.md.
"""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import unicodedata


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "website/data"
MAIN = "papers/{}/paper.tex"
POINT = re.compile(r"([xg])(\d+),(\d+)(?:,\d+)?:([-0-9]+),([-0-9]+)")
SETTINGS = {"X Offset": 0, "Y Offset": 0, "Magnification": 1000, "Unit": 1}


def check(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(maxsize=32)
def revision_blob(name, commit):
    check(re.fullmatch("[0-9a-f]{40}", commit) and
          re.fullmatch(r"(?:Solution\.lean|[a-zA-Z0-9_.-]+(?:/[a-zA-Z0-9_+(). -]+)+)", name) and
          not {".", ".."}.intersection(name.split("/")), (name, commit))
    return subprocess.check_output(
        ["git", "cat-file", "blob", f"{commit}:{name}"], cwd=ROOT)


def lines(data):
    # GitHub counts LF-delimited lines. Some older proof files have form feeds.
    return data.removesuffix(b"\n").split(b"\n")


def normalized(page, pdf):
    # Include any overfull boxes outside the crop. Only ignore differences of
    # whitespace, Unicode compatibility forms and hyphens between Latin letters.
    text = page.get_text(clip=pdf.INFINITE_RECT())
    compact = "".join(unicodedata.normalize("NFKC", text).split())
    return re.sub(r"(?<=[a-zA-Z])-(?=[a-zA-Z])", "", compact)


def overview(original, build, page_count):
    import pymupdf as pdf

    with pdf.open(original) as a, pdf.open(build / "main.pdf") as b:
        check(len(a) == len(b) == page_count, f"{original} page count changed")
        sizes = {}
        for page, (p, q) in enumerate(zip(a, b), 1):
            check(all(abs(x - y) < 1 for x, y in zip(p.rect, q.rect)) and
                  normalized(p, pdf) == normalized(q, pdf),
                  f"{original} page {page} differs from the rebuild")
            sizes[page] = (q.rect.width, q.rect.height)
    return sizes


def parse_events(raw, sizes):
    """Read physical coordinates of TeX horizontal nodes and glue from paper.tex."""
    events = defaultdict(list)
    tags, pages = set(), set()
    settings = {}
    page = None
    check(next(raw).strip() == "SyncTeX Version:1", "unknown SyncTeX format")
    for record in raw:
        prefix, _, value = record.strip().partition(":")
        if prefix == "Input":
            tag, name = value.split(":", 1)
            if Path(name).name == "paper.tex":
                tags.add(int(tag))
        if prefix in SETTINGS:
            settings[prefix] = int(value)
        if record.startswith("{"):
            page = int(record[1:])
            pages.add(page)
        if record.startswith("}"):
            page = None
        match = POINT.match(record) if page else None
        if not match or int(match[2]) not in tags:
            continue
        width, height = sizes[page]
        # SyncTeX stores 65536 scaled points per TeX point and 72.27 pt/in.
        x, y = (int(match[i]) * 72 / (65536 * 72.27) for i in (4, 5))
        if 16 < x < width - 16 and 28 < y < height - 32:
            events[int(match[3])].append((page, y / height, match[1]))
    check(settings == SETTINGS, f"unsupported SyncTeX scale {settings}")
    check(tags and pages == set(sizes), "SyncTeX source or page index differs")
    return events


def markers(events, first, last):
    """One approximate margin rule per physical page of an inclusive source range."""
    selected = [event for line in range(first, last + 1) for event in events.get(line, [])]
    # Prefer horizontal positions. Only use glue when the whole range lacks
    # the first kind of event. Ignore solitary stray events on overflow pages.
    kind = "x" if any(k == "x" for _, _, k in selected) else "g"
    pages = defaultdict(list)
    for page, y, tag in selected:
        if tag == kind:
            pages[page].append(y)
    return [[page, max(0, round(min(ys) * 1000) - 23), min(1000, round(max(ys) * 1000) + 8)]
            for page, ys in sorted(pages.items()) if len(pages) == 1 or len(ys) >= 2]


def stage(directory, paper):
    import pymupdf as pdf

    directory.mkdir()
    for source in paper.parent.glob("*.tex"):
        shutil.copyfile(source, directory / source.name)
    with pdf.open(paper) as doc:
        return "xelatex" if "xdvipdfmx" in doc.metadata["producer"] else "pdflatex"


def verify(key, record, outline, folder, count):
    original = ROOT / "papers" / key / "paper.pdf"
    digest = hashlib.sha256(original.read_bytes()).hexdigest()
    check(digest == record["sha256"] == outline["sha256"], f"{key} changed edition")
    events = None
    if folder:
        build = folder / key
        for tex in original.parent.glob("*.tex"):
            check((build / tex.name).read_bytes() == tex.read_bytes(), f"{tex} rebuild source")
        sizes = overview(original, build, outline["pages"])
        with gzip.open(build / "main.synctex.gz", "rt", encoding="utf-8") as raw:
            events = parse_events(raw, sizes)
        count["pages compared"] += len(sizes)
    verify_sources(key, record, count, events)


def verify_sources(key, record, count, events=None):
    primary = MAIN.format(key) if "sha256" in record else None
    files = record["files"]
    if primary:
        check(sum(name == primary for name, _ in files) == 1, f"{key} missing manuscript")
    sources = []
    for name, revision in files:
        if not primary and not name.startswith("catalogue/"):
            check(revision == record["commit"], f"{key} wrong proof edition in {name}")
        data = revision_blob(name, revision)
        if name == primary:
            check(data == (ROOT / primary).read_bytes(), f"{key} differs from pinned TeX")
        sources.append(lines(data))
    for note in record["notes"]:
        count["topics"] += 1
        for source in note["sources"]:
            index, first, last, *printed = source
            check(0 <= index < len(files), f"{key} source {index}")
            name = files[index][0]
            check(1 <= first <= last <= len(sources[index]) and
                  b"".join(sources[index][first-1:last]).strip(), f"{key} {name} {first}-{last}")
            check(len(printed) <= 1 and (not printed or name == primary), f"{key} misplaced rule")
            if events is not None and name == primary:
                actual = markers(events, first, last)
                check((printed or [[]])[0] == actual, f"{key} {first}-{last} expected {actual}")
            count["pinned citations"] += 1
            if printed:
                count["marked citations"] += 1
        count["topics on paper"] += any(len(x) == 4 for x in note["sources"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--stage", type=Path, help="copy sources to a fresh directory")
    mode.add_argument("--build-folder", type=Path, help="verify a SyncTeX rebuild of each PDF")
    parser.add_argument("ids", nargs="*", help="one or more paper slugs (default all)")
    args = parser.parse_args()
    notes = json.loads((DATA / "reading-notes.json").read_text())
    outlines = json.loads((DATA / "paper-contents.json").read_text())
    proofs = json.loads((DATA / "proof-notes.json").read_text())
    released = {r["id"]: r["commit"] for r in json.loads((ROOT / "results.json").read_text())["results"]}
    check(not set(notes).intersection(proofs), "duplicate reading guides")
    count = Counter()
    instructions = []
    if args.stage:
        args.stage.mkdir()
    for key in args.ids or sorted(notes.keys() | proofs.keys()):
        check(re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", key), key)
        if key in proofs:
            check(proofs[key]["commit"] == released[key], f"{key} changed proof")
            verify_sources(key, proofs[key], count)
            count["guides to proof files"] += 1
            continue
        verify(key, notes[key], outlines[key], args.build_folder, count)
        count["papers"] += 1
        if args.stage:
            engine = stage(args.stage / key, ROOT / "papers" / key / "paper.pdf")
            instructions.append(f"{key}\t{engine}\n")
    if args.stage:
        (args.stage / "list.tsv").write_text("".join(instructions))
    print(", ".join(f"{n} {name}" for name, n in count.items()))


if __name__ == "__main__":
    main()
