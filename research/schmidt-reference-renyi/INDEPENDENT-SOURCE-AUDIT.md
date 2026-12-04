# Independent mathematical and raw-endpoint audit (APPT Max, 4 Dec 2026)

This is an internal audit of the mathematical argument and actual Lean definitions, not a separate kernel replay or a novelty certification. The independent reviewer used the actual pinned source and original public statements. The coordinator received the following exact receipt.

- `NegativeAllIndices.lean` SHA256 `4b1cb978ba77ec4aafad5be0e0904120eed210d1f2350bb94c0b50afb1297127`.
- `NegativeShannonPhysical.lean` SHA256 `bc3add9622a3fd205583294fff8cdfb9c05476746d4d3d7add55bacd704db109`.
- `AllIndices.lean` SHA256 `b8171a82b6e8de2110411524392396328fe2b7700fe570300944d2d559378b00`.
- Mathematical manuscript before the verification status appendix, SHA256 `e6f2c0ca60efd321f764b1e5662b77598a721ef5f745000f8d7e1a34d216a35c`.

**Math and semantic scope: PASS.** The reviewer rechecked the exact sign gates: for nonintegral p below 2, floor(p)+5 gives four negative derivative factors; for nonintegral p above 2, floor(p)+4 gives three; p=1 with k=6 gives +2 exactly; odd p≥3 with k=p+2 gives −2; Shannon k=6 gives Δ=48 ln(27/256)<0. The sparse circuit is Sidon for k≥5, so autocorrelation signs imply exact zero-character multiset cancellation. The nonzero-character finite continuous leading limit and exact Shannon quadratic/log-scale cancellation are valid. Physical normalization and the entropy denominator match the source. The combined endpoint concerns actual normalized Schmidt wavefunctions and genuine paired permutations, not surrogate Fourier moments. The constructive one-swap statement in the manuscript is valid, although the final universal predicate only requires an existential permutation. The explicit rational fifth-order bounds were rechecked.

**Source/priority:** Cao–Cheng–Hamma arXiv:2403.07056v4, Theorem 4 and Appendix D.1, already state order-two sorting among computational-basis arrangements; it is credited. Liu–Cui arXiv:2607.10714v2, Section II and Eq. (6), assert sorted-reference minimization over local unitaries with a general Rényi index. The full-support counterexample has genuinely minimal-size reference systems and lies in the same local-unitary orbit; this disproves their broad all-orders claim. Strict margin and tie-breaking prove an open set of strictly decreasing spectra, so the counterexample is not a nongeneric degeneracy. Sierant arXiv:2609.13106v2, Conjecture 1 and Section VIII.2, distinguish the central order-two unrestricted unitary problem from the question of higher indices. The central order-two conjecture (including its E27 catalogue formulation) is not resolved by the present theorem. The restricted positive result extends to every integer ≥2; negative results apply even among paired permutations and hence to full local-unitary minimization. The classical upper-majorant problem is credited to Rains (1978), Green–Ruzsa (2004), and the earlier Hardy–Littlewood literature. Targeted searches have not located the same Schmidt lift but are not an exhaustive priority search.

Primary URLs:
- https://arxiv.org/html/2607.10714v2
- https://arxiv.org/html/2609.13106v2
- https://arxiv.org/html/2403.07056v4
- https://doi.org/10.4153/CJM-1978-079-3
- https://arxiv.org/abs/math/0303244

No outreach or external publication occurred.
