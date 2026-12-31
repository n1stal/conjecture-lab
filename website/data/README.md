# Website publication data

The website reads the formal catalogue from [results.json](../../results.json).
It preserves original scopes, status labels, source commits, author credits,
related proofs and earlier versions. [catalogue.mjs](catalogue.mjs) supplies
short titles, summaries and fields. [manuscripts.mjs](manuscripts.mjs) holds
historical versions, separately released proof packages, companion papers and
selected references from manuscript bibliographies.

## Citations and follow-up work

[citations.json](citations.json) lists public sources that refer to Jaime
Nistal’s work. For a paper or repository manuscript, check the text and
bibliography. Record the page or source lines, link to that version and
describe how the authors use or acknowledge the result. Update a record
when a paper moves or changes editions. Preserve its ID for incoming links.

Use the result ID in `works` for catalogue entries. For a separate preprint
or research note, put the title and public source in `other` and reuse that
key for every citation. Count distinct manuscripts and cited works separately.
Keep encyclopedia entries, problem listings and assessments in their own
groups. Update `asOf` and the dated README snapshot when reviewing new sources.

## Full catalogue citation index

The [source register](../../docs/received-citations.json) connects each incoming
reference to its exact work. Use a release ID for a catalogue result and a
specific URL for a notebook or external paper. Keep stable record IDs when
updating evidence. Put alternate editions, page links and related discussions
under the same ID in [citation-links.json](citation-links.json).

Run `python3 scripts/build_citable_catalogue.py` from the repository root to
refresh formal records. The generator preserves earlier version links in the
catalogue seeds. The website adds preprints and notebook links when it builds.
The [overview](citations.json) remains an editorial selection with its own
stable anchors. Count each direct paper and manuscript once across both pages.
The build writes the entire register, including the supporting links, to
`/catalogue/citations/records.json`. The selection uses `/citations.json`.

## Adding a preprint

Follow the [research and release standard](../../docs/research-release-standard.md)
first. A metadata check can recognize a documented release. It cannot evaluate
a proof, establish priority or perform independent review.

For an already reviewed paper, use a direct directory under
`papers/<lowercase-hyphenated-id>/`. The loader checks for these files.

- `README.md` starts with a level-one title and describes the exact result,
  its scope and prior work. Prefer a paragraph beginning with **Result.**
  The verification paragraph should state the actual completed independent
  AI review and distinguish it from both Lean verification and human peer review.
- `paper.pdf` and `paper.tex` are the released files. The source credits Jaime
  Nistal and discloses AI assistance.
- Provide the SHA-256 digest of **each** file in `README.md` or `SHA256SUMS`.
  Run `sha256sum paper.pdf paper.tex` inside the paper directory. Standard
  checksum lines, two-column Markdown tables, and named PDF and TeX SHA-256
  bullets are supported.

See [a complete release](../../papers/symplectic-hexhouse-octagon/README.md).
The loader uses the first result paragraph and links the full release
record, sources and supporting files. It skips unfinished work, conflicting
or missing checksums, and unrecognized review records. An existing formal
entry always takes precedence. An automatically discovered paper can enter
only the AI-reviewed preprint list. It cannot create a formal registration
or a featured selection.

After confirming the public aiXiv record, link it in the paper's README
using the label and URL format in
[this release](../../papers/csikvari-almost-integral-trees/README.md).
The label `aiXiv:` followed by the identifier is reserved for that paper.
Use descriptive titles when citing other aiXiv results. The site checks
that the identifier matches the URL and tests reject duplicates across
preprints. A `checks/` directory links readers to the verification files
at the same commit as the paper.

## Optional editorial metadata

[preprints.json](preprints.json) is keyed by paper directory name. All fields
are optional. A new qualifying paper needs no change to this file.
The key order sets the reading order within the curated preprints.
Additional preprints follow in reverse date order.

| Key | Meaning |
| --- | --- |
| `date` | ISO release date such as `2026-12-20`. Prefer this if the TeX date lacks a day and the repository is checked out with shallow history. |
| `area` | Display field. Reuse an existing field where possible. Without this, the loader checks the title and falls back to **Other**. |
| `shortTitle` | Concise listing title. The original title remains on the article. |
| `summary` | One or two plain-text sentences for the index. The fallback is the first sentence of the result. |
| `status` | `hold` excludes this preprint. `preprint` still requires all release checks. No value can grant registration or featured status. |

The date defaults to a full calendar date in the TeX source, then the
available Git history for the manuscript. Source links pin the latest
commit that touched the paper directory. A shallow checkout can only
supply the checked-out revision and its date. If building a source export
without Git metadata, supply its full `GITHUB_SHA` and provide an explicit
date for undated manuscripts. The loader skips papers with no date source.

Run `node --test website/lib/corpus.test.mjs` from the repository root.
To inspect the loaded index, run the following command.

```sh
node --input-type=module -e 'import {loadCorpus} from "./website/lib/corpus.mjs"; console.table(loadCorpus().entries.filter(e => e.track === "preprint").map(({id, date, area}) => ({id, date, area})))'
```

## Paper contents

[The section index](paper-contents.json) records physical PDF pages,
starting at 1. Each entry is bound to the exact PDF by SHA-256. A changed
or unindexed PDF still opens normally, with the outline omitted. A paper
without bookmarks has no inferred section links.

To refresh the index from the repository root, use a Python 3.11
environment with PyMuPDF 2.2 (MuPDF 1.28.6). Only the offline maintenance
step requires Python. Generate the list of public manuscripts first.

```sh
node --input-type=module -e '
  import { loadCorpus } from "./website/lib/corpus.mjs"
  const linked = loadCorpus().entries.filter(e => e.links.pdf)
  console.log(JSON.stringify(Object.fromEntries(linked.map(e => [e.id, e.links.pdf]))))
' > /tmp/linked-papers.json
python3 scripts/extract_paper_contents.py --links /tmp/linked-papers.json \
  --audit /tmp/paper-contents-audit.json --check
python3 scripts/test_paper_contents.py
node --test website/lib/paper-contents.test.mjs
```

Inspect the audit and run the extractor again without `--check` to
update the file. The extractor accepts a top-level section or appendix
only when the PDF bookmark, named destination and printed heading agree.
Two mathematical labels need explicit repairs tied to their edition,
original bookmark, destination and printed heading. Never derive links
from the position of a phrase in the body of the paper.

## Reading guides

[The guide index](reading-notes.json) ties each editorial question to one or
more cited passages. File entries pair a repository path with a full commit.
Each citation gives the zero-based file index, first line and last line
(one-based, inclusive). For the primary TeX source a fourth field may give a
list of `[page, top, bottom]` triples. The page number counts physical PDF
sheets from 1. Vertical positions run from 0 to 1000 down the sheet.

Put the most useful source first. A topic that depends only on a supplement
links straight to the supplement. Keep the order of published topics stable
because links such as `#passage-3` use those numbers. Distinguish the claim
in the paper from a companion result, historical note, or separate formal
verification. Check both the source and the visible page before publishing.
The margin rule locates the passage approximately. The pinned line links
give the exact citation. The guide and paper outline both disappear on a
digest mismatch.

Check citations against a full Git checkout with Python 3.11 or later.

```sh
python3 -B scripts/check_reading_notes.py
node --test website/lib/guide.test.mjs
```

To reproduce the printed locations, install the same PyMuPDF as for the
section index. Build the image once, then typeset copies of the sources in
a disposable directory with networking and shell escape disabled. The
published manuscripts remain untouched.

```sh
docker build -t nistal-tex-print:reader-check scripts/reading-notes
folder=$(mktemp -d)
python3 -B scripts/check_reading_notes.py --stage "$folder/work"
docker run --rm --network=none --cap-drop=ALL --security-opt=no-new-privileges \
  --user "$(id -u):$(id -g)" --pids-limit=48 --cpus=2 --memory=760m --memory-swap=760m --read-only \
  --mount "type=bind,src=$folder/work,dst=/work" --tmpfs /tmp:rw,size=128m \
  nistal-tex-print:reader-check
python3 -B scripts/check_reading_notes.py --build-folder "$folder/work"
```

Both Python commands accept optional paper IDs at the end. Use the same
selection for both. The checker compares page counts, dimensions and
normalized text on each physical page, including overfull boxes. It folds
Unicode compatibility forms, whitespace and ASCII hyphens between Latin
letters. It then finds each cited TeX range in the SyncTeX output, using
horizontal positions where available and glue positions otherwise. It
reports discrepancies instead of modifying the published map. Recheck
disputed breaks on the original pages, especially after TeX version changes.

The browser downloads the local PDF.js modules and paper only when someone
opens the reader. It checks the PDF digest before painting. Ordinary PDF
links, `#page=` destinations and immutable Git links work without scripts.

For formal results without a standalone manuscript, [proof
notes](proof-notes.json) supply the same labels and inclusive line
references. These entries are bound to their formal commit. The first
reference is the primary reading link. All proof and Lean references
come from that exact commit. An additional historical catalogue link can
point to a later revision, for example to identify a related result.
Re-run `scripts/check_reading_notes.py` after a proof edition changes.
The website skips any guide whose revision differs from the release.
No PDF resources are required for these entries.
