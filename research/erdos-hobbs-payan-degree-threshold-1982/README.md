# Improved degree thresholds for disjoint maximal independent sets

**Jaime Nistal and Codex (OpenAI).** [Research manuscript](papers/paper.pdf) · [LaTeX source](papers/paper.tex) · [Formal crosswalk](STATEMENTS.md).

The 1982 authors' qualitative prediction that the sufficient degree-deficit exponent 1/2 is not sharp is correct: every nonempty graph of minimum degree greater than N−N^(4/7) has two disjoint inclusion-maximal independent sets. An explicit obstruction family has order at least t^13 and maximum closed degree at most 30t^8 in the complement, giving an improved obstruction exponent 8/13. The precise optimal exponent remains open; the human manuscript additionally establishes all-order interpolation and existence of the exponent, not separate formal endpoints.

Run `python3 verify.py --audit-only` for integrity. For a strict replay start from a clean extraction, use the pinned elan toolchain and Lake dependencies (`lake update`, `lake exe cache get`), then run `python3 verify.py`. Alternatively specify `--packages /path/to/.lake/packages --lean /path/to/lean`. No local project OLean cache is needed. See BUILD-RECORDS.tsv, ENDPOINTS.txt, FINAL-AXIOMS.txt and SEAL.txt for exact receipts.
