# Exact finite absolute-sector certificates for modulus five

This is the finite base of the Blanco generalized pancake spectral-gap project. It uses the actual Fourier sector operator on labeled permutations, not an assumed quotient or a floating-point eigenvalue.

## Compressed selected-prefix argument

For any list of labels and selected marked subset, choose the cut after exactly j selected labels, immediately before the next selected label (or at the end). Reversing such a prefix leaves the cut invariant because its next selected label, when present, is not touched. Thus each selected move is a genuine involution. Distinct j give distinct cuts. The selected subsequence is reversed on its first j positions, and every discarded label can be required to carry charge zero. Consequently the cumulative charge of a selected actual prefix is exactly that of the selected word. The other generator contributions sum to a nonnegative number, since the complement of the chosen edges is also involution-closed and |cos|<=1.

A positive integer supersolution on the first m selected charge digits therefore lower-bounds the actual real absolute sector on all permutations. The weighted AM-GM identity checks this independently of the numerical witness generation. Extra neutral labels are harmless: retain any m labels containing every charged label. If at least five charges are present, retain all nonzero labels and inspect only the first five. This works even when the fifth selected cut precedes many additional charged labels.

## Certificate design

* For 2-4 nonzero charges and n<=16, choose a size-m certificate with m<=n and all charged labels retained. The exact dispatch exhausts every integer quadruple of counts summing to 2,3,4. Exceptions are the two inverse pairs, plus the precise small signed patterns handled separately in the global proof.
* Every certificate verifies a positive integer V and the inequality
  `Σ_k upperWeight(prefixCharge(k)) * V(prefixReverse(k,w)) <= (m*10^8 - t) V(w)`.
  The upper weights 100000000, 30901700, 80901700 are rigorously above 1, a5, b5 (the first is exact).
* The root integer eigenvectors are found numerically only as candidate data. All final inequalities are checked in the Lean kernel with closed Boolean rfl or decide +kernel. The proof has no dependency on SciPy, NumPy, floating arithmetic, external checks, or Lean.ofReduceBool.
* Packed-mask lookup is untrusted as an indexing heuristic, and every admissible word is checked by the proven recursive verifier. It uses the mask of nonzero positions and base-5 order code to choose an exact packed integer bucket.
* Charge conjugation preserves every absolute weight and prefix reversal. It transfers certificates to mirrored charge multisets. For the balanced pattern 2233 the packed bucket identities are exact, and only words whose first nonzero charge is 2 need checking; the other orientation follows by the formal conjugation bridge.
* For five nonzero charges at length 5, only ten multisets need nonconstant positive witnesses; all other multisets satisfy the .93 row potential. Five representative tables and their conjugates, with a completely checked finite row-potential predicate, establish .93 for every five-charge word.
* Actual betaUpperN values are exact checked Rayleigh upper bounds in FiveBetaUpper; 0.955 covers all n<=16, and 0.93 covers all n<=9.

## Entry points

`Pancake.five_small_abs` (actual n<=16, 2<=nzCount5<=4, allowed finite classes), and
`Pancake.five_many_small_abs` (actual n<=9, at least five nonzero charges) are in the frozen reachable entry module FiniteBundles. The latter is also exported by FiveConcrete.

The package's only non-Mathlib external dependencies are PancakeAbsModel, PancakeFiveRoots and FiveBetaUpper in the larger Blanco proof. BUILD_ORDER.txt lists reachable modules, excluding abandoned/duplicate provisional certificates. RELEASE_MANIFEST.json pins exact source digests. All verification uses Lean 4.36.0 and the existing pinned Mathlib workspace. For a strict replay, add the containing directories to LEAN_PATH then compile each source in topological order with -DwarningAsError=true -o <same stem>.olean.

The proofs use only the standard axioms propext, Classical.choice and Quot.sound.
