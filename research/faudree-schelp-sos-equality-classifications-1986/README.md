# Equality cases in two block-agreement theorems of Faudree, Schelp and Sós

**Jaime Nistal and Codex (OpenAI).** [Research manuscript](papers/paper.pdf) · [LaTeX source](papers/paper.tex) · [Formal crosswalk](STATEMENTS.md).

The explicit final question on p.332 of the authors' 1986 paper asks for all equality families in their two binary block-agreement theorems. We give full classifications over arbitrary finite nonempty blocks and all parameters. Cyclic consecutive agreement yields products of block-complement selectors and a merged endpoint selector, with exact separately described boundary regimes. For arbitrary block agreement, the even-codimension equality families are threshold products of local selectors; the odd-codimension families are precisely neighborhoods of edge-valued fields with a local adjacent-orbit compatibility rule that suffices globally.

The known binary diametric equality prerequisite (Frankl 2017) is independently credited and rederived in the formal package. The separate arbitrary-pattern cyclic translate conjecture (I3) remains open.

Run `python3 verify.py --audit-only` for integrity. For a strict replay start from a clean extraction with the pinned elan toolchain and Lake dependencies (`lake update`, `lake exe cache get`), then `python3 verify.py`. Alternatively specify `--packages /path/to/.lake/packages --lean /path/to/lean`. No local project OLean cache is needed. See BUILD-RECORDS.tsv, ENDPOINTS.txt, FINAL-AXIOMS.txt and SEAL.txt for exact receipts.
