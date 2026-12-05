# A multiscale counterexample to a weak-intersection conjecture of Erdős and Sós

**Jaime Nistal and Codex (OpenAI).** [Research manuscript](papers/paper.pdf) · [LaTeX source](papers/paper.tex) · [Formal crosswalk](STATEMENTS.md).

A uniform lower bound on independence in every induced subgraph, proportional to the square root of its size, does not force any fixed gap from one half in the weak-intersection density. This answers Problem 7 of the 1986 paper, not the distinct triangle-free Problem 2.

Run `python3 verify.py --audit-only` for integrity. For a strict replay start from a clean extraction, use the pinned elan toolchain and Lake dependencies (`lake update`, `lake exe cache get`), then run `python3 verify.py`. Alternatively specify `--packages /path/to/.lake/packages --lean /path/to/lean`. No local project OLean cache is needed. See BUILD-RECORDS.tsv, ENDPOINTS.txt, FINAL-AXIOMS.txt and SEAL.txt for exact receipts.
