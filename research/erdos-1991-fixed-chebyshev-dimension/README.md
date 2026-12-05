# Fixed Chebyshev interpolation: full-dimensional convergence sets

**Jaime Nistal and OpenAI Codex.** [Paper (PDF)](papers/paper.pdf) · [LaTeX](papers/paper.tex) · [Exact formal statements](STATEMENTS.md).

For every continuous real function on [-1,1], the set on which the signed arithmetic means of Lagrange interpolants at the fixed first-kind Chebyshev roots converge to the function has Hausdorff dimension one in every nontrivial open subinterval. This negates the separate everywhere-divergence question posed by Erdős (1991, p.254), restated by Szili and Vértesi (2011, §4.6(D)). This does not contradict the historical almost-everywhere divergence result and does not assert positive Lebesgue measure or a single common point for all continuous functions. The countable-family extension in the paper is mathematical-only.

An isolated clean replay checked 28 project modules and 13 pinned Mathlib dependencies. Both literal endpoints print only Lean's three standard axioms. Independent mathematical, source/provenance, and raw/archive audits passed internally. Not externally peer reviewed.

For package integrity run `python3 verify.py --audit-only`. For clean replay install the pinned Lean/Lake dependencies (`lake update`, `lake exe cache get`) then run `python3 verify.py`, or provide `--packages /path/to/.lake/packages --lean /path/to/lean`. No project OLean cache is shipped.
