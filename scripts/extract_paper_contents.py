#!/usr/bin/env python3
"""Build a digest-bound index of verified, top-level PDF bookmarks.

Offline maintenance only. Use PyMuPDF 2.2 (MuPDF 1.28.6) for the audited build.
Page text can confirm a bookmark but can never create one or change its page.
"""

import argparse
from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import re
import sys
import unicodedata

import pymupdf as pdf


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "website/data/paper-contents.json"
SLUG = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")
ANCHOR = re.compile(r"(section\*?|appendix)\.([A-Za-z0-9]+)")
SUSPECT = re.compile(r"\?\?|\ufffd|[\\{}$]|\b(?:qquad|texorpdfstring|numberline)\b")
SUPER = str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")

# A bookmark may use the PDF-string alternative of \texorpdfstring. Only
# restore notation actually printed in the matching edition's heading.
BAXTER = "d13e9c77d68c51aed9ba4cfd06796ea5e96e9dfab5a9b5444d5679ff0ff8f06d"
HAMMING = "7c351d35c824cd656fe6291a8135f7c958a39eb836f004816c420acddd9de662"
HANANI = "5d5a06e4e19617a5c3b676a2ed9d867b814830ebace37e82362635bf2df5cb3c"
PAULI = "33da3799a22a10e99743569da353ee9b0e0f67bd65bae3303ab4fba242ca3def"
PAULI_CORRECTED = "544c02718ca2f835eb8fb72543d5ea1a1d31848ba4b4d05ac3bc99ad4eb14ffc"
PRINTED = {
    (BAXTER, "section.2", "The positive radius: actual L2 products and a resolvent"):
        "The positive radius: actual L² products and a resolvent",
    (HAMMING, "section.6", "One positive rank-one block for k at least 64"):
        "One positive rank-one block for k ≥ 64",
    (PAULI, "section.5", "Haah's cubic model at degeneracy four"):
        "Haah’s cubic model at degeneracy four",
    (PAULI_CORRECTED, "section.5", "Haah's cubic model at degeneracy four"):
        "Haah’s cubic model at degeneracy four",
}
SAMPLES = {
    ("duffus-sands-1999", "section.2"),
    ("duffus-sands-1999", "section.3"),
    ("amnesiac-flooding", "section*.2"),
    ("f16-wigner-entropy", "section.6"),
    ("erdos-917-critical-graphs", "appendix.B"),
    ("optimal-binary-hamming-words", "section.3"),
    ("klr-subunit-area-exact-leading", "section.5"),
}


class Skip(ValueError):
    """Reason for omitting an unverified outline item."""


def visible(text):
    # Keep word boundaries. Math glyph spacing differs between PDF strings
    # and display text even for the same formula.
    words = " ".join(unicodedata.normalize("NFC", text).split())
    return re.sub(r" *([+≥]) *", r"\1", words)


def block_label(block):
    """Preserve mathematical superscripts and the original line breaks."""
    spans = [s for line in block["lines"] for s in line["spans"]]
    if not any((s["flags"] & pdf.TEXT_FONT_BOLD) or
               re.search("Caps|CSC", s["font"]) for s in spans):
        return None
    lines = []
    for line in block["lines"]:
        text = "".join(s["text"].translate(SUPER) if s["flags"] & pdf.TEXT_FONT_SUPERSCRIPT
                       else s["text"] for s in line["spans"])
        if text.strip():
            lines.append(text.strip())
    return "\n".join(lines)


def confirm_heading(page, dest, tag, title, sha):
    # Named destinations in this corpus are PDF coordinates, measured from
    # the bottom left. Text block coordinates are measured from the top left.
    point = pdf.Point(dest) * page.transformation_matrix
    if not (math.isfinite(point.x) and math.isfinite(point.y) and point in page.rect):
        raise Skip("destination outside physical page")
    prefix = tag.group(2)
    accepted = {visible(title)}
    if tag.group(1) != "section*":
        accepted.update(prefix + sep + visible(title) for sep in (" ", ". "))
    found = []
    for block in page.get_text("dict", flags=0)["blocks"]:
        delta = block["bbox"][1] - point.y
        if not -8 <= delta <= 12:
            continue
        printed = block_label(block)
        if not printed:
            continue
        candidate = printed
        mode = "literal"
        # This Computer Modern grave accent is a separate glyph in extracted
        # text. The bookmark itself already contains the correct Unicode à.
        if (sha, tag.group()) == (HANANI, "section.4") and "Ces\x60aro" in candidate:
            candidate = candidate.replace("Ces\x60aro", "Cesàro")
            mode = "separate accent"
        if visible(candidate) not in accepted:
            candidate = re.sub(r"(?<=\w)-\n(?=\w)", "", candidate)
            mode = "discretionary hyphen"
        if visible(candidate) in accepted:
            found.append((printed, round(delta, 2), mode))
    if len(found) != 1:
        raise Skip("destination has no unique matching heading")
    return found[0]


def check_bookmark(doc, names, item, sha):
    _, original, page, action = item
    if (not isinstance(original, str) or not original.strip() or SUSPECT.search(original)
            or any(unicodedata.category(c).startswith("C") for c in original)):
        raise Skip("illegible or unresolved bookmark")
    if not isinstance(action, dict):
        raise Skip("invalid action")
    name = action.get("nameddest")
    tag = ANCHOR.fullmatch(name) if isinstance(name, str) else None
    if action.get("kind") != pdf.LINK_NAMED or not tag or name not in names:
        raise Skip("unsupported or missing named destination")
    dest = names[name]
    if (type(page) is not int or not 1 <= page <= doc.page_count or
            action.get("page") != page - 1 or dest.get("page") != page - 1):
        raise Skip("physical page and named destination disagree")
    to = dest.get("to")
    if (not isinstance(to, (list, tuple, pdf.Point)) or len(to) != 2 or
            not all(isinstance(n, (int, float)) and math.isfinite(n) for n in to) or
            action.get("to") != to):
        raise Skip("missing or inconsistent destination coordinates")
    bookmark = unicodedata.normalize("NFC", " ".join(original.split()))
    title = PRINTED.get((sha, name, bookmark), bookmark)
    printed, delta, mode = confirm_heading(doc[page - 1], to, tag, title, sha)
    if title != bookmark:
        mode = "printed math"
    return dict(title=title, page=page), dict(destination=name, bookmark=bookmark,
                                            heading=printed, offset_pt=delta, check=mode)


def extract(path, slug, audit, counts):
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    with pdf.open(stream=raw, filetype="pdf") as doc:
        if doc.is_repaired or doc.needs_pass or doc.page_count < 1:
            raise Skip("unreadable, repaired or protected PDF")
        record = dict(sha256=sha, pages=doc.page_count, sections=[])
        try:
            outline = doc.get_toc(simple=False)
            names = doc.resolve_names() if outline else {}
        except (RuntimeError, ValueError):
            audit["omitted"].append(dict(id=slug, reason="unreadable outline or name tree"))
            return record
        if not outline:
            audit["no_outline"].append(slug)
            return record
        for ordinal, item in enumerate(outline, 1):
            if item[0] != 1:
                counts["nested"] += 1
                continue
            counts["top_level"] += 1
            try:
                link, proof = check_bookmark(doc, names, item, sha)
                if link in record["sections"]:
                    raise Skip("duplicate page and heading")
            except Skip as exc:
                audit["omitted"].append(dict(id=slug, ordinal=ordinal, reason=str(exc)))
                continue
            record["sections"].append(link)
            counts[proof["check"]] += 1
            offset = proof["offset_pt"]
            low, high = audit.get("offset_range_pt", [offset, offset])
            audit["offset_range_pt"] = [min(low, offset), max(high, offset)]
            if proof["check"] != "literal" or (slug, proof["destination"]) in SAMPLES:
                audit["samples"].append(dict(id=slug, **link, **proof))
        # Equal pages retain document order, including multiple section
        # starts and a possible bibliography on the same physical sheet.
        record["sections"].sort(key=lambda s: s["page"])
        return record


def make_index(root, links=None):
    if links is None:
        ids = sorted(p.parent.name for p in (root / "papers").glob("*/paper.pdf"))
    else:
        ids = sorted(links)
    if not ids:
        raise ValueError("no manuscripts found")
    records, counts = {}, Counter()
    audit = dict(engine=list(pdf.version[:2]), no_outline=[], omitted=[], samples=[])
    for slug in ids:
        source = f"papers/{slug}/paper.pdf"
        primary = "/" + source
        link = primary if links is None else links[slug]
        if (not SLUG.fullmatch(slug) or not isinstance(link, str)
                or link.split("?", 1)[0] != primary):
            raise ValueError(f"unexpected primary link for {slug!r}")
        try:
            record = extract(root / source, slug, audit, counts)
            if link not in (primary, primary + "?v=" + record["sha256"][:16]):
                raise ValueError(f"unexpected PDF edition for {slug!r}")
            records[slug] = record
        except (Skip, pdf.FileDataError) as exc:
            reason = str(exc) if isinstance(exc, Skip) else "unreadable PDF"
            audit["omitted"].append(dict(id=slug, reason=reason))
    counts.update(documents=len(records), pages=sum(v["pages"] for v in records.values()),
                  with_sections=sum(bool(v["sections"]) for v in records.values()),
                  sections=sum(len(v["sections"]) for v in records.values()))
    audit["counts"] = dict(sorted(counts.items()))
    return records, audit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT, help="checkout with papers/")
    parser.add_argument("--links", type=Path, help="optional JSON map of slug to primary PDF URL path")
    parser.add_argument("--output", type=Path, default=OUT)
    parser.add_argument("--audit", type=Path, help="optional report of omissions and heading evidence")
    parser.add_argument("--check", action="store_true", help="compare against existing index without replacing it")
    args = parser.parse_args()
    targets = [p.resolve() for p in (args.output, args.audit) if p]
    if (any(p.suffix != ".json" for p in targets) or len(set(targets)) < len(targets)
            or (args.links and args.links.resolve() in targets)):
        parser.error("provide separate .json paths for output, audit and link map")
    links = json.loads(args.links.read_text(encoding="utf-8")) if args.links else None
    if args.links and not isinstance(links, dict):
        parser.error("--links must be a JSON object mapping slugs to primary PDF URL paths")
    records, audit = make_index(args.root, links)
    data = (json.dumps(records, ensure_ascii=False, indent=2) + "\n").encode()
    audit["manifest_sha256"] = hashlib.sha256(data).hexdigest()
    if args.audit:
        args.audit.write_text(json.dumps(audit, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(audit["counts"], ensure_ascii=False))
    print("No outline:", ", ".join(audit["no_outline"]) or "none")
    for item in audit["omitted"]:
        print("Omission:", item, file=sys.stderr)
    if args.check:
        if args.output.read_bytes() != data:
            raise SystemExit("paper contents differ from the checked index")
    else:
        args.output.write_bytes(data)


if __name__ == "__main__":
    main()
