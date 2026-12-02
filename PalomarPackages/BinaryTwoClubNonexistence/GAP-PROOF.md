# A uniform gap below maximum scattered size

For an n-dimensional F₂-subspace U of K², K=F_{2^n}, let L(U) be its set of projective points (one-dimensional K-subspaces meeting U nontrivially). If some projective point has F₂-intersection dimension at least two, then

    |L(U)| + n ≤ 2^n + 2.

In particular, this bounds every nonscattered maximal-rank binary linear set, not just a club. This new broad consequence uses the same determinant obstruction as the specific source Problem 5.0.7. It is not a full classification of linear-set cardinalities.

The chart and Moore determinant are exactly as in GENERAL-PROOF.md, with no assumption of only one heavy point. Every slope a has multiplicity c(a)=2^{d(a)}−1, with d(a) the F₂-intersection dimension of its projective line with the graph. Define e(a)=(c(a)−1)/2 (natural subtraction), E=Σ_a e(a), S={a:c(a)=0}, m=|S|. Since each positive multiplicity is odd, the exact identity

    c(a) + 1_{a∈S}=1+2e(a)

holds also when c(a)=0. Summing over K and using Σ c(a)=2^n−1 gives m=1+2E. Nonscatteredness implies some c(a)≥3, so E≥1 and m≥3. Define monic V(T)=∏_a(T+a)^{e(a)}, of degree E. Matching all factors gives D(T)F(T)=(T^{2^n}+T)V(T)^2, where D is the slope polynomial and F=∏_{a∈S}(T+a).

If n≥m+3, then m+1≤2^n, so precisely the even-coefficient extraction in GENERAL-PROOF.md applies with H=V², an arbitrary monic square, rather than a power of one linear factor. It proves F'=V², and hence D=Σ_{a∈S} Q_a. For every proper index set of the Dickson matrix the principal minor is Σ_{a∈S} a^s, exactly as before. The arbitrary-size weighted three-label Rayleigh grid contradiction therefore applies unchanged and gives n≤m+2. A projective chart preserves dimensions at all projective lines; its vertical line meets U only at zero, and finite slopes are exactly the occupied projective points. Thus |L(U)|=2^n−m and the asserted bound follows.

The actual Lean model `linearSetCount` uses `Nat.card` of the subtype of one-dimensional K-subspaces whose actual F₂-intersection has positive dimension, not a tagged surrogate. The proof of that cardinality equality is an explicit equivalence with the finite set of occupied slopes. `NonScattered` means existence of a line whose intersection dimension is at least two. All of the algebra, dimensional graph normal form, finite multiplicity counting, polynomial identities, and final contradiction are machine checked. No external theorem beyond Mathlib is assumed.

For a binary k-club, m=2^k−1; hence n≤2^k+1, since |L(U)|=2^n−(2^k−1). For k=2, n≥6 is impossible, answering the exact source. The package also retains independent strict proofs of both specific and arbitrary-k theorems.
