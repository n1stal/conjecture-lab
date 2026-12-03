# Independent AI mathematical audit, 3 December 2026

The independent reviewer checked exactly ClarisseSpectrum.lean
(SHA256 082ac965851f9e69a7298d6750a9413c5c2d756f3b0569e8ace5f2087016ee7b) and ClarisseLargeSharpness.lean
(SHA256 677215b3c7c60981504a6a45e276a74142d391def47d711b7f73d2669feec628), alongside arXiv:2604.02420v4
Section 5.1, Conjecture 1, Equations (26)-(27).
The reviewer found no mathematical or source-alignment gap.

At chi=2 the original constants are 1/(D+14) and
15 sum_{i<c} lambda_i + (D-15c+14) lambda_c >= 1,
c=ceil((D-1)/15)=floor((D+13)/15). The actual threshold
decomposition tI + sum p_i E_i - sum n_i E_i has a remaining
identity coefficient a=t-sum p_i/14-sum n_i>=0 precisely under
the displayed source inequality, because the spectrum sums to one.
This works in every actual globally rotated eigenbasis. The original
definition's attainability phrase describes exact Schmidt number;
the nested convex SNFS_chi sets used in the conjecture explicitly
describe the upper bound. The Lean conclusion is the intended <=2.

The physical embedding/compression of the four-level maximally
entangled state uses local isometries, and local compression preserves
Schmidt number at most two. It follows that beta=14 is optimal for
every finite system in which both local dimensions are at least four.
This is not a claim about chi>=3 or multiple-copy distillability.

This is an independent AI audit, not a human peer review. Exact source
replay and comparator receipts are separate.
