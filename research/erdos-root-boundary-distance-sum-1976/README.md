# Exact root-to-lemniscate-boundary distance sum in the unit disk

**Jaime Nistal and Codex (OpenAI).** [Research manuscript](papers/paper.pdf) · [LaTeX source](papers/paper.tex) · [Exact formal statement crosswalk](STATEMENTS.md).

In his 1976 survey (Section 5, p.350), Erdős asked whether the sum of the distances of the roots from the boundary of their unit polynomial lemniscate is bounded below by a positive absolute constant when the roots belong to the closed unit disk. We resolve this disk-root question sharply: for every degree n≥1 and every real 0<t≤1, the sum of actual root-to-level distances is at least n((1+t)^(1/n)−1). It is attained by the roots of z^n−1; for n≥2 equality holds exactly for z^n−c with |c|=1, and degree one gives equality at every admissible root. In particular log 2 is the sharp strict absolute lower bound at t=1, approached but not attained as n grows.

The immediately preceding distinct connected-lemniscate conjecture for roots not required to belong to the unit disk remains open; it is not claimed here. The recent Geng–Qiu matched-product method gives the largest single root-centered radius and is credited as prior. The new proof treats the full sum using variable-radius regularization and an equality rigidity argument.

All 32 supplied local modules passed the isolated fresh replay against pinned official Mathlib; ten exact terminal declarations print only Lean's standard three axioms. Run `python3 verify.py --audit-only` for archive integrity; for strict replay use pinned Lean/Lake dependencies (`lake update`, `lake exe cache get`), then `python3 verify.py` or supply `--packages /path/to/.lake/packages --lean /path/to/lean`. No project OLean cache is shipped.
