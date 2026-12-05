# An explicit counterexample to the proposed lower bound for interval polynomial lemniscates

**Jaime Nistal and Codex (OpenAI).** [Research manuscript](papers/paper.pdf) · [LaTeX source](papers/paper.tex) · [Exact formal statement crosswalk](STATEMENTS.md).

For every integer m≥61, there is an actual monic complex polynomial of degree m⁷ with all roots in [−2,2] whose strict unit lemniscate has planar area at most (256π⁵+1440)/m⁸. Consequently for every c>0 and N there is an actual degree n≥N interval-root polynomial with strict lemniscate area<c/n, refuting Remark 4.2. Theorem 4.1 and Remark 4.4 for the unmodified Chebyshev sequence are not refuted. No exact all-degree order or optimal constant is claimed.

All 11 supplied project modules passed isolated fresh verification against pinned Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842; 3 exact terminal declarations have only propext, Classical.choice and Quot.sound. Source, raw receipts, original closure manifest and current integrity manifest are included. No source or verification receipt has changed for this narrowed manuscript edition.

Run python3 verify.py --audit-only to check distribution integrity. For a strict replay start from a clean source directory, install the pinned Lean/Lake dependencies and run python3 verify.py, or provide --packages and --lean for an existing pinned setup. No compiled project cache is shipped. Independent internal audits do not constitute human peer review or certified priority.
