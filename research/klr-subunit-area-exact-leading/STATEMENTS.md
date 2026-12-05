# Exact source and theorem scope

Original [Krishnapur, Lundberg and Ramachandran, On the area of polynomial lemniscates, arXiv:2503.18270v1 (2025), §6.3](https://arxiv.org/pdf/2503.18270) asks for the fixed subunit order 1/n. The theorem proves that conjecture and determines the exact coefficient, without a unit-level claim.

Actual polynomial and area definitions are in source/KLRPolynomialBase.lean and source/KLRBase.lean. diskMinimumArea and circleMinimumArea in source/KLRLeadingExtrema.lean are genuine infima over all root maps in the closed disk or unit circle; no minimum attainment assumption is used.

Four terminal endpoints in source/KLRLeadingFinal.lean:
- KLR2025.leading_exact_area_formula: actual Lebesgue volume of a strict sublevel of a monic complex polynomial of positive degree equals a lower integral of reciprocal squared derivative norms on actual inverse roots at regular values (finite null critical-value exception).
- KLR2025.leading_kernel_integral: exact planar kernel integral over a disk, −π log(1−s²/|a|²) for 0<s<|a|.
- KLR2025.klr_fixed_subunit_exact_leading: for each fixed 0<t<1, lim n·diskMinimumArea(n,t)=−π log(1−t²).
- KLR2025.klr_fixed_subunit_exact_leading_circle: identical circle-root limit.

All four exact declarations have only the standard three Lean axioms. The inherited 13-module order proof is retained unchanged as dependency source. The manuscript presents the four checked terminal results and their proof ingredients only.
