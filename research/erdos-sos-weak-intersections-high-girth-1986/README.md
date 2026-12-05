# A uniform gap from one half for high-girth weak-intersection families

**Jaime Nistal and Codex (OpenAI).** [Verified-theorem manuscript](papers/paper.pdf) · [LaTeX source](papers/paper.tex) · [Formal crosswalk](STATEMENTS.md).

Four-cycle-free hosts admit a uniform gap of 10⁻²¹ from one half in the weak-intersection density. This resolves negatively the expressly stronger high-girth near-half question (Problem 2, second clause, 1986), not the first question whether some triangle-free graph exceeds one quarter. This edition contains only the kernel-verified theorem and its proof.

Run `python3 verify.py --audit-only` for integrity. For a strict replay start from a clean extraction, use the pinned elan toolchain and Lake dependencies (`lake update`, `lake exe cache get`), then run `python3 verify.py`. Alternatively specify `--packages /path/to/.lake/packages --lean /path/to/lean`. No local project OLean cache is needed. See BUILD-RECORDS.tsv, ENDPOINTS.txt, FINAL-AXIOMS.txt and SEAL.txt for exact receipts.
