# An exact variational law for the maximum number of components of polynomial lemniscates

**Jaime Nistal and OpenAI Codex.** [Paper (PDF)](papers/paper.pdf) · [LaTeX](papers/paper.tex) · [Exact formal statements](STATEMENTS.md).

For every nonempty compact K in the complex plane, the maximal number of connected components of the open unit lemniscate of an actual monic degree-n polynomial with all roots in K, divided by n, converges to the largest mass a Borel probability measure on K assigns to the nonnegative locus of its extended logarithmic potential. This weak maximum is attained and equals the strict-positive-mass supremum. All probability measures, including atomic and infinite-energy measures, are permitted; the singular diagonal is handled by decreasing logarithmic truncations. This answers the all-compact strengthening of Question 1 in Ghosh's 2025 thesis (Chapter 4, p.62) and the geometric question in his earlier joint work with Ramachandran. It subsumes the capacity-one asymptotic but does not assert exact n components in any degree. Arbitrary exponential levels, spatial recovery and slow-rate constructions remain separate mathematical-only supplements.

An isolated clean replay checked 23 project modules (eight new and fifteen previously verified) and 29 pinned official Mathlib dependencies. Both exact endpoints use only Lean's three standard axioms. Independent mathematical, source and raw/provenance audits passed. No external human peer review.

For package integrity run `python3 verify.py --audit-only`. For clean replay install the pinned Lean/Lake dependencies (`lake update`, `lake exe cache get`) then run `python3 verify.py`, or provide `--packages /path/to/.lake/packages --lean /path/to/lean`. No project OLean cache is shipped.
