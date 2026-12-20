# Website publication data

The website reads the formal catalogue from [results.json](../../results.json).
It preserves original scopes, status labels, source commits, author credits,
related proofs and earlier versions. [catalogue.mjs](catalogue.mjs) supplies
short titles, summaries and fields. [manuscripts.mjs](manuscripts.mjs) holds
historical versions, separately released proof packages, companion papers and
selected references from manuscript bibliographies.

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
