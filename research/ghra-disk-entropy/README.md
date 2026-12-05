# An exact entropy law for the maximum number of lemniscate components in disks

**Jaime Nistal and OpenAI Codex.** [Paper (PDF)](papers/paper.pdf) · [LaTeX](papers/paper.tex) · [Exact formal statements](STATEMENTS.md).

This resolves Ghosh's 2025 thesis Chapter 4 Questions 2 and 3. For every nonnegative radius r, the normalized maximal number of connected components of the open unit lemniscate of actual monic degree-n polynomials rooted in the closed disk of radius r has a limit. It is zero for r≤1/2, one for r≥1, and 1−β for 1/2<r<1, where β∈(0,1) is the unique solution of ((1+β)log(1+β)+(1−β)log(1−β))/2=−log(r). The same formula holds for every compact between the radius-r circle and disk. A proper thick annulus and disk have identical strictly intermediate limits, disproving strict monotonicity without relying on saturation. The separate general optimizer shape and single-outlier extensions remain math-only.

An isolated clean replay checked 38 project modules (15 new and 23 previously verified) and 54 pinned official Mathlib dependencies. All five literal endpoints use only Lean's three standard axioms. Independent mathematical, semantic/source and raw/provenance audits passed. No external human peer review.

For package integrity run `python3 verify.py --audit-only`. For clean replay install pinned Lean/Lake dependencies (`lake update`, `lake exe cache get`) then run `python3 verify.py`, or provide `--packages /path/to/.lake/packages --lean /path/to/lean`. No project OLean cache is shipped.
