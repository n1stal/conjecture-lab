# Divisible mixed-dimensional projective systems: a proof of Kurz's Remark B.1

**Jaime Nistal, with OpenAI Codex (AI research and formalization).**

## Statement and provenance

Sascha Kurz, [Divisible additive codes, arXiv:2611.41770v1](https://arxiv.org/html/2611.41770v1), Theorem 4.25 proves the length characterization when the divisibility constant is a power of the field order. Remark B.1 asks whether the same characterization holds for every power of the characteristic. The following argument proves this for all the requested parameters. The previously proved necessity criterion, points-only constructions and line exchanges are credited to Kurz; the additional semigroup argument combines these constructions to cover the entire claimed set. We reproduce the geometric ingredients in Lean rather than assume them as new axioms.

Let F be a field of order q=p^e, with p prime and e≥1. Let Δ=p^k, h≥2 and n≥1. A projective h-system is a finite multiset of nonzero vector subspaces of F^v, of dimensions at most h. It is Δ-divisible if for every hyperplane H the number of its members *not* contained in H is divisible by Δ. Multiplicities are allowed; no spanning condition is imposed, as in the source definition. The conjectured characterization is

    a Δ-divisible projective h-system of cardinality n exists
    if and only if ρ=0 or n>qρ,

where ρ=n mod Δ. The code lengths here allow mixed dimensions, not faithful (uniform-dimension) systems.

## 1. Necessity

Suppose a system with n members exists in F^v. For every nonzero linear functional its kernel is a hyperplane; the number of members contained in that kernel is congruent to ρ modulo Δ and is therefore at least ρ.

There are q^v−1 nonzero linear functionals. Fix a nonzero member U. Choosing any nonzero u in U shows that the number of nonzero functionals vanishing on all of U is at most q^(v−1)−1: such a functional must vanish at u, one independent linear condition on the dual space. Counting incidences between members (with multiplicity) and nonzero functionals which vanish on them gives

    (q^v−1)ρ ≤ n(q^(v−1)−1).

If ρ>0 and n≤qρ then the right-hand side is at most ρ(q^v−q), strictly less than the left-hand side. This contradiction proves necessity. This is also the conclusion of Kurz's Lemma 4.22.

## 2. Parameters and geometric constructions

Write k=eℓ+r where 0≤r<e. Put c=p^r, d=p^(e−r), so q=cd, 1≤c<q, Δ=cq^ℓ. Write [s]_q=1+q+⋯+q^(s−1) (and [0]_q=0), and let M=c[ℓ]_q. The identities

    Δ=(q−1)M+c,
    Δ+M=c[ℓ+1]_q,
    [ℓ+2]_q=d(Δ+M)+1

follow from the geometric sum formula.

All constructions below fit in the same ambient vector space F^(ℓ+2), using only dimensions one and two. Hence multiset sums of available constructions are again Δ-divisible.

### 2.1. Low lengths

Take a two-dimensional subspace L. Its q+1 one-dimensional subspaces have weight q under every linear functional not vanishing identically on L, and weight 0 otherwise. Replacing q copies of L by all its q+1 points preserves all weights and increases the cardinality by one.

Start with Δ copies of L. Performing this exchange s times produces length Δ+s for every s≥0 with qs≤Δ.

### 2.2. A large generator

All one-dimensional subspaces in an (ℓ+2)-dimensional vector space form the simplex point system of length [ℓ+2]_q. Every nonzero linear functional has weight q^(ℓ+1)=dΔ. This follows by subtracting the [ℓ+1]_q points of its kernel from the [ℓ+2]_q points of the full space.

Therefore the length [ℓ+2]_q=d(Δ+M)+1 is available.

### 2.3. High lengths adjacent to Δ+M

In a subspace U of dimension ℓ+1, take c copies of every one-dimensional subspace. The length is c[ℓ+1]_q=Δ+M; every nonvanishing functional has weight cq^ℓ=Δ. A vanishing functional has weight zero.

There is a family of at least [ℓ−1]_q pairwise point-disjoint lines in U, with the convention [0]_q=0 when ℓ=0 or ℓ=1. For ℓ=2 choose a single line. For ℓ≥3 let K be an extension of F of degree ℓ−1, choose α in K outside F, and identify U with F²⊕K. For each t in K define the two-dimensional F-subspace

    L_t = { (x,y,(x+αy)t) : x,y ∈ F }.

The first two coordinates prove that it has dimension two. If a vector lies in both L_s and L_t with s≠t, then (x+αy)(s−t)=0. Since 1 and α are F-linearly independent, x=y=0 and the vector is zero. Thus these q^(ℓ−1) lines are pairwise disjoint as projective point sets, and q^(ℓ−1)≥[ℓ−1]_q.

Replace the q+1 points of any selected line by q copies of that line. This is the inverse exchange from Section 2.1, preserves all weights and reduces the length by one. Each of the c copies of the projective point system permits any number of exchanges from zero up to [ℓ−1]_q, independently. Consequently every length

    Δ+M−j,   0≤j≤c[ℓ−1]_q

is available (with zero upper bound if ℓ≤1).

### 2.4. Every length in the initial interval

The previous constructions supply Δ+s for every integer 0≤s≤M. If qs≤Δ, use Section 2.1. Otherwise ℓ≥1 and s>cq^(ℓ−1). Since M=c[ℓ−1]_q+cq^(ℓ−1), we have 0≤M−s≤c[ℓ−1]_q. Section 2.3 with j=M−s applies.

Thus the length set contains the whole interval Δ, Δ+1, …, Δ+M and the additional generator d(Δ+M)+1. These geometric ingredients are closely related to the constructions already listed in Kurz's Remark B.1 and Section 4.3.

## 3. The semigroup argument

We now prove these generators suffice for every admissible n. Write n=mΔ+ρ with 0≤ρ<Δ.

If ρ≤mM, express ρ as a sum of m nonnegative integers at most M (greedily taking as much as M each time). Adding the corresponding m members of the interval gives n. This includes ρ=0.

Suppose instead that ρ>mM. Let x=ρ−mM>0. Admissibility is (q−1)ρ<mΔ. Substituting Δ=(q−1)M+c and cancelling gives

    (q−1)x<mc.

We claim dx≤m. If dx>m, integrality implies mc≤(dx−1)c=qx−c. Combining this with the displayed strict inequality gives x>c. But then

    (q−1)x ≥ (q−1)(c+1) ≥ qc,

since q≥c+1. Hence mc>qc and m>q. In particular,

    ρ=mM+x > qM+c=Δ+M≥Δ,

contrary to ρ<Δ. This proves the claim.

The following exact decomposition now uses only the established generators:

    n = x [d(Δ+M)+1] + (m−dx)(Δ+M).

Indeed the right side equals m(Δ+M)+x=mΔ+ρ. Both coefficients are nonnegative integers. The geometric constructions and their multiset sums thus produce a Δ-divisible system of length n.

This completes the proof of the characterization for every power of the characteristic.

## 4. Formal verification

The selected theorem is `KurzLengths.characteristic_power_hyperplane_characterization` in `Solution.lean`. The predicate `RealizesHyperplanes` quantifies over all multisets of submodules of F^v, their actual Mathlib dimensions, and every codimension-one submodule. The proof establishes equivalence with the linear-functional weight model, proves necessity by counting all nonzero dual forms, constructs the finite-field lines and point sets, and verifies every arithmetic step of the semigroup argument.

The final theorem has the standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound`. There are no new axioms, omitted proofs or numerical-only cases. The result concerns systems allowing mixed dimensions, as in Remark B.1; it does not purport to settle the separate faithful-code length problems.

## References

Sascha Kurz, *Divisible additive codes*, arXiv:2611.41770v1, especially Section 2, Lemma 4.22, Lemma 4.23, Theorem 4.25, and Remark B.1.
