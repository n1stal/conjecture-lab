# Equality in Fajtlowicz's independence-number bound

This package supplies a constructive structural proof of the equality characterization asked in §7 of Abiad, Kumar and Pragada, [Localization of the Caro-Wei bound and its applications to bipartiteness](https://arxiv.org/abs/2609.00210v1).

A nonempty finite graph has `alpha*(Delta+omega+1)=2*n` if and only if it is either a disjoint union of cliques of identical order, or a disjoint union of complements of triangle-free w-regular graphs with independence number w and identical order N>2w.

The proof is elementary: private-clique saturation, exchange of maximum independent sets, balanced overlap sizes, and a clique-capacity contradiction for three anchors. See [PROOF.md](PROOF.md) for the full mathematical argument. The actual Lean theorem is `Fajtlowicz.fajtlowicz_equality_classification` in `Solution.lean`. No assumed extremal-graph theorem is used.

The model includes all graphs of positive finite order, not merely connected or regular graphs. The equality statement is exact. The full historical literature search is limited by paywalled access to Fajtlowicz's 1984 original; no prior full characterization was located in accessible sources. This is an AI-assisted mathematical result with kernel verification, not human peer review.

Use `lake build Solution` with the pinned toolchain and dependency manifest, or compile the modules in BUILD_ORDER.txt. Challenge.lean is an independent statement-only reference with its intentional theorem placeholder; no Solution proof imports it.
