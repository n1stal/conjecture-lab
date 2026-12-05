# Cofactor sets: direct dimension reduction by coordinate compression
## Grouped continuation of the 4 December 2026 logarithmic-scale proof

This revises §4 of ERDOS539-SQRTLOG-SCALE.md (SHA256 5c62e0aa5074d8aae4f1e3c7c165693e7d860f117662be67d1589c45f9a81e21). The earlier proof used weak integer PFR (already employed by Kitamura for a qualitative lower). The following independent reduction replaces that theorem completely with elementary simultaneous coordinate compressions alone. It is a strengthening/simplification of the same grouped result, not a separate filing.

## 1. Coordinate-compression lemma

Let F⊂Z^D be finite nonempty, |F|=n, and |F−F|≤Kn, K≥1. We will simultaneously compress F and −F, avoiding both Plünnecke and PFR.

For a coordinate i, view F as fibres A_u⊂Z over the other D−1 coordinates u. Compress it to C_i(F), replacing each nonempty A_u by {0,…,|A_u|−1}, with empty fibres remaining empty.

Three exact facts hold.

(a) |C_i(F)|=|F|.

(b) For any two finite sets F,H, |C_i(F)+C_i(H)|≤|F+H|. In fact C_i(F)+C_i(H)⊂C_i(F+H). Over a base coordinate vector t, every contribution of a pair of nonempty fibres u+v=t is the interval {0,…,|A_u|+|B_v|−2}, where A_u is a fibre of F and B_v a fibre of H. The original sumset fibre over t includes A_u+B_v, and |A_u+B_v|≥|A_u|+|B_v|−1 for two nonempty integer sets (translate A_u by min B_v and B_v by max A_u; the intersection is exactly max A_u+min B_v). Therefore every such compressed interval is contained in the compressed original sumset fibre.

(c) For every subset I of coordinates, |π_I C_i(F)|≤|π_I F|. If i∉I the projection is unchanged. Otherwise π_I C_i(F)⊂C_i(π_I F): a projected compressed point with i-coordinate k comes from a full fibre of original size at least k+1; that fibre's scalar coordinate values are all present in the corresponding projected original fibre. The latter consequently has size ≥k+1, so the point belongs to its compressed interval. Then use (a).

Each previously compressed coordinate j remains nonnegative and downward closed after compressing a different coordinate i. Indeed, as j decreases within its nonnegative range, the original i-fibres are nested by the downward closure at j; hence their cardinalities and the resulting initial intervals are nested in the same order. Compression at i itself makes all i-fibres nonnegative and downward closed.

For a set of coordinates J let R_J be the reflection flipping the sign of exactly the coordinates in J. For all i,J,

    C_i(R_J F) = R_{J\{i}} C_i(F).

To verify this, the base vector of a fibre is reflected on the other coordinates in J, while the scalar fibre is either unchanged or negated depending on whether i belongs to J. Its cardinality is unchanged, so after replacing it by the nonnegative initial interval the sign flip on i disappears; the other sign flips remain.

Compress F and −F simultaneously in the same coordinate order. After the coordinates J have been compressed, the second set equals the reflection of the first on the uncompressed coordinates, by the displayed identity and induction from R_all F=−F. By (b) their sumset never increases, starting from F+(−F)=F−F. At the end both sets are the same downset G⊂Z_{≥0}^D, so

    |G|=n,   |G+G|≤Kn,   |π_I G|≤|π_I F| for every I.           (C1)

Downward closure means every integer vector between 0 and an element of G lies in G, by successively decreasing coordinates. No claim that positive-difference sets decrease under compression is made (that would be false).

## 2. A low-dimensional original projection

For x∈G define supp(x)={i:x_i>0}. For each ε∈{0,1}^D supported on supp(x), x−ε∈G and 2x−ε∈G+G. These sums are distinct for distinct pairs (x,ε), since componentwise ceil((2x−ε)/2)=x and then ε is recovered. Consequently

    Σ_{x∈G} 2^|supp(x)| ≤ |G+G| ≤ Kn.                         (C2)

Let G₀={x∈G:2^|supp(x)|≤2K}. If more than n/2 points lay outside G₀, their contributions alone in (C2) would exceed Kn. Thus |G₀|≥n/2. By the pigeonhole principle some z∈G+G is represented as x+y with x,y∈G₀ in at least

    |G₀|²/|G+G| ≥ n/(4K)                                    (C3)

ordered ways. The represented first endpoints x are distinct, because y=z−x. Every such x is supported on I=supp(z), since x,y have nonnegative coordinates; likewise supp(z) is contained in the union of the supports of any one representing pair. Hence

    d:=|I| ≤ 2 log₂(2K)=2+2 log₂K,

and π_I is injective on the represented first endpoints. Combining (C1) and (C3),

    |π_I F| ≥ n/(4K),    d≤2+2 log₂K.                         (C4)

This is a direct original-coordinate projection reduction, not a claim about the affine rank of a subset. Coordinate projection commutes with the componentwise positive-part map and cannot increase the cardinality of D(F). This is exactly the property needed in the cofactor problem.

The case d=0 is allowed: the projection has size one and (C4) gives n≤4K.

## 3. Stronger finite-dimensional exponent and equivalent Lean-friendly baseline

The geometric argument in the preceding sealed note remains unchanged in structure. We make two improvements/variants, both independently checked.

(1) Instead of δ_d=1/(6d−4), take

    δ_d=1/(4d−2), α_d=1/2+δ_d=d/(2d−1).

The recurrence exponent e=(3α_p+α_q)/(2(1+2α_p)), p≤q, now satisfies

    e−α_{p+q} = (b−a)(b−a−2)/[4b(a+1)(a+b+2)],
    a=4p−2, b=4q−2.

This is nonnegative because b−a is a nonnegative multiple of 4. For q>2p, b≥2a, a+b+2≤2b and the numerator ≥b²/8. Thus e−α_{p+q}≥1/(256p). The cutoff is now T=ln n>64dR, R=ln(16L(n)), so the asymmetric pivot loss ≤dR/(4p) is absorbed exactly. When T≤64dR, the elementary g≥√n pays δ_d T≤32R. Pure signs in d≥2 now have surplus .75−α_d≥1/12, still more than sufficient. All other constants remain unchanged. The result is

    g_d(F) ≥ 2^(−32d) Z(n)^(−32 log₂(2d)) n^(d/(2d−1)),         (C5)
    Z(n)=16(1+floor log₂ n).

(2) For Lean, the regular-prefix lemma can be implemented without recursive deletion: for each point x in the original F, take the conditional ratio r_i/s_i of the cardinalities of its occupied prefix fibre before and after specifying coordinate i. Classify x by the vector of dyadic exponents of floor(r_i/s_i). At most L(n)^d profiles occur, so one class E has m≥n/L(n)^d. In a fixed profile write B_i=2^e_i. Every selected leaf satisfies B_i s_i≤r_i<2B_i s_i. The product ∏B_i≤n by telescoping r_i/s_i along any selected leaf. At each selected parent prefix, at most 2B_i selected children can occur, since each child's original mass exceeds parent mass/(2B_i) and their original fibres are disjoint. Therefore for any I every projection fibre of E has size ≤∏_{i∉I}2B_i. The same dense comparison type and reverse-anchor count as Lemma 1 gives max a_F≥m/(2^(3d/2)√n)≥√n/(2^(3d/2)L(n)^d). In this slightly weaker baseline, the common-pivot denominator is B_d=2^(1+3d/2)L(n)^d≤Z(n)^d, which is all the improved constant ledger needs. A ratio band implemented by difference of two floor base-2 logarithms has width factor four instead of two, changing the product lemma's logarithmic loss from ln2/4 to ln2/2. This also fits within the displayed constants 32 in (C5).

No other change in the local product/orthant argument is required.

## 4. Final cofactor logarithmic scale

Write Q=|D(F)| and K=Q²/n≥1. Then |F−F|≤Kn. From (C4) choose projected B=π_I F with m≥n/(4K), m≤n, and d≤2+2 log₂K. If d=0, ln K≥ln n−ln4. Otherwise apply (C5), |D(B)|≤Q and Z(m)≤Z(n):

    ln Q ≥ α_d(ln n−lnK−ln4)
               −32d ln2−32 log₂(2d) lnZ(n).

Let s=ln n, t=lnK. Substituting lnQ=(s+t)/2 gives

    δ_d s ≤ (α_d+1/2)t+α_d ln4
                 +32d ln2+32 log₂(2d) lnZ(n).
 
Using δ_d≥1/(4d), α_d≤1, d≤2+2t/ln2, this implies
s≤C₁(t+1)²+C₂(t+1)log₂(2d)lnZ(n). If t≥√s there is nothing to prove; otherwise d=O(√s), and the latter term is O(√s(log s)²)=o(s). Hence t≥c√s for all sufficiently large n. The explicit lower coefficient is absolute and does not depend on ambient dimension. With the exact prime valuation bridge, this proves

    H(n) ≥ √n exp(c√ln n).

Together with the earlier Schmitt et al upper in Appendix A Theorem A.1 of arXiv:2607.09474v1, the resulting exact growth *scale* is

    H(n)=√n exp(Θ(√ln n)).

As before this does not determine H(n) to multiplicative constants or the leading coefficient in the exponent, and it is not a complete resolution in the stronger modern Formal Conjectures sense. Credit KitaKen1's earlier H/√n→∞ and coordinate-projection reduction with weak PFR; that method motivated this work but is not required by the new proof.

For the formalization, no Plünnecke or PFR theorem is needed. The argument consists of finite-set cardinalities, elementary integer-fibre compression, elementary real logarithms, and classical unique factorization for the actual cofactor bridge. New source remains uncompiled as of this note; no external publication claim.

## 5. References

- Erdős, Problems and results on combinatorial number theory (1973), p.125, https://www.renyi.hu/~p_erdos/1973-21.pdf .
- Granville–Roesler (1999), DOI10.1080/00029890.1999.12005050; Holzman–Lev–Pinchasi (2008), DOI10.1017/S0963548308009139.
- Green–Tao, Compressions, convex geometry and the Freiman–Bilu theorem, arXiv:math/0511069v2, Lemma 2.8 (coordinate initial-interval compression and sumset monotonicity); earlier compression literature cited therein. See also Lim–Mudgal–Pohoata–Shao, arXiv:2512.14403v1, §2 Definition 2.2 and Facts 2.3–2.4.
- ProofCouncil, arXiv:2607.09474v1, Appendix A Thm A.1 (prior matching upper).
- KitaKen1, https://github.com/KitaKen1/erdos-539-sqrt-disproof , prior square-root divergence; immutable commit 78e0a02a462321e110c182b58e48dbbb8280ad4b (Apache-2.0).
