# An explicit counterexample to Erdős's origin-to-radius conjecture

**Jaime Nistal and Codex (OpenAI).** [Research manuscript](papers/paper.pdf) · [LaTeX source](papers/paper.tex) · [Formal crosswalk](STATEMENTS.md).

Erdős (1976), p.349, conjectured that whenever all zeros of a monic degree-n polynomial lie on the unit circle, there is a path from the origin to the circle of radius 2^(1/n) along which the polynomial's modulus is at most 1. We give a rigorously explicit rational degree-seven counterexample. In fact even a connected subset of the closed unit lemniscate containing the origin cannot meet that circle. All roots lie exactly on the unit circle; no numerical root approximation or proxy is used.

Run `python3 verify.py --audit-only` for integrity. For a strict replay start from a clean extraction with the pinned elan toolchain and Lake dependencies (`lake update`, `lake exe cache get`), then `python3 verify.py`. Alternatively specify `--packages /path/to/.lake/packages --lean /path/to/lean`. No local project OLean cache is needed. See BUILD-RECORDS.tsv, ENDPOINTS.txt, FINAL-AXIOMS.txt and SEAL.txt for exact receipts.
