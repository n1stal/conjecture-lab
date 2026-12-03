# Linear stability for the union-closed size problem at every cardinality

Research proof, 3 December 2026. **Mathematical extension; not an end-to-end Lean theorem.** The separate literal simply-rooted existence conjecture has a checked Lean proof; it is not the same assertion. No priority or publication claim is made here.

## Statement and provenance

Write `w(A)=Σ_{A∈A}|A|`; `I(t)` is the initial colex segment of size `t` and `W(t)=w(I(t))`. Let `f(m)` be the minimum of `w` among union-closed families of size `m`, with no restriction on ambient dimension. [Balla–Bollobás–Eccles](https://igorballa.com/nov-30-UC.pdf) (JCTA, [DOI](https://doi.org/10.1016/j.jcta.2012.10.005), Thm 3, §4) determined `f(m)` and characterized its unique minimizer up to permutation and adjoining unused coordinates. For `m≥1`, put `k=ceil(log₂m)`, `M=2^k`. On a `k`-element support J choose a distinguished coordinate x. Except for the trivial k=0 case the minimizer is

    F_m = P(J) \ {{x}∪A : A∈I(M−m)},

where this colex order is on J without x. In particular `P(J\{x})⊆F_m`. Coordinate complementation is NOT allowed in the final comparison. Reversal and complement symmetry of binary colex, or BBE's formula directly, gives

    f(m)=(k+1)m−W(m)−M.                                  (1)

[Eccles, author preprint §7, p.18](https://arxiv.org/pdf/1311.2298#page=18) describes general stability for this minimizer as an open direction and says that no precise stability conjecture is proposed there. This is distinct both from his numbered rooted-count conjecture and from the precise dimension-free simply-rooted question on the following page.

**Theorem.** There is a universal constant K such that for every nonempty union-closed F of m rows in a finite ambient cube there is an embedding of the genuine minimizer F_m (using only a coordinate permutation and unused coordinates) such that

    |F △ F_m| ≤ K [w(F)−f(m)].                            (2)

The linear order is best possible even for sequences with relative deficit going to zero. No lower bound on ambient density, no dyadic restriction, and no separating/full-ground hypothesis is required. This is a stability theorem about the union-closed *size* problem, not the full Frankl half-frequency conjecture.

### Classical input: arbitrary-size edge-isoperimetric stability

Take C to be an absolute constant from [Ellis–Keller–Lifshitz, Theorem 1.5](https://arxiv.org/pdf/1612.06680#page=4) ([published DOI](https://doi.org/10.19086/da.3668)), in the unnormalized convention `|D△G|≤C(|∂D|−|∂Lex|)` where G is weakly isomorphic to a lexicographic segment of size |D|. For a downset D with m rows, internal edges number w(D); the colex maximizer has W(m) internal edges. Accordingly there is an origin-anchored, coordinate-permuted colex initial G with

    |D △ G| ≤ 2C[W(m)−w(D)].                            (3)

Indeed, a weak cube isometry is a coordinate permutation followed by coordinate flips. The reference lex segment can be arranged as an origin-anchored colex initial by these same operations. Apply downward compressions to an arbitrary weakly isomorphic segment on its complemented coordinates; equivalently sort both bits in every affected coordinate. D stays fixed. Sorting each two-point fibre is a contraction in symmetric difference, and the result is the origin version of that segment since the signs of its other monotone directions are unchanged. Finally G is contained in a coordinate support cube with `ceil(log₂m)` free coordinates. We specifically require the full arbitrary-*cardinality* EKL theorem, rather than just the power-of-two case or the weaker entropy bound for downsets.

## 1. Find a small support for the projection

Let the ambient cube be P([n]), `E=w(F)−f(m)`. Fix any order of rising compressions on F. [Reimer's interval theorem](https://doi.org/10.1017/S0963548302005230), also BBE Theorem 4, gives an injective rising map onto an upset U, and the intervals `[A,u(A)]` are pairwise disjoint. Write `T_A=[n]\u(A)` and `D={T_A:A∈F}`; D is a downset of size m. For each original row put

    e_A = k−|A|−|T_A| ∈ ℤ.

The full interval has `2^(n−k+e_A)` members, hence `Σ 2^e_A ≤ M`. Equation (1) gives the exact split

    E=[W(m)−w(D)] + [M−m−Σ e_A].                        (4)

Both brackets are nonnegative: for every integer e, `ψ(e)=2^e−1−e≥0`; and `M−m−Σ e_A=(M−Σ 2^e_A)+Σ ψ(e_A)`. Consequently (3) gives a k-coordinate set J containing all but at most CE of the upper complements T_A. We use half the symmetric-difference bound because D and G have the same number of rows.

The original projections `A∩J` are distinct for all rows with `T_A⊆J`. Indeed `(A∩J)∪([n]\J)` lies in `[A,u(A)]` in each such case, so equal projections contradict interval disjointness. Let

    A₀={A∩J:A∈F},  m₀=|A₀|=m−h.

A₀ is a genuinely union-closed projection and `0≤h≤CE`. We do not assert that it consists only of the original pure rows supported on J.

## 2. Put all exterior rises first

Keep this J and perform a **new** full rise, raising all exterior coordinates first and the coordinates in J afterwards. Formula (4) and the bound `Σψ(e_A)≤E` hold anew. At the end of the exterior stage, the fibre over a fixed original projection X⊆J is a nonempty upset of the exterior cube if X occurs, hence has a unique exterior-top row; no row with any other projection can enter this fibre in that stage. The final J rises preserve exterior membership. Thus exactly one original representative per X∈A₀ has final `T_A⊆J`; call these good. The remaining h original rows, bad, correspond bijectively to `D\P(J)` for the new downset D. It is not necessary or assumed that the new rising downset equals the first one.

Partition `D\P(J)` by the first exterior element i, in a fixed ordering. After erasing i, its part is a downset D_i: any subset still, after i is restored, has i as its first exterior element and is present by downward closure. Writing `h_i=|D_i|`, the standard downset bound `w(D_i)≤(h_i/2)log₂ h_i` implies

    Σ_bad |T_A| ≤ h + ½ h log₂ h,                         (5)

with `0 log 0=0`. Also `e≤1+ψ(e)` at every integer e, since `2^e≥2e`. The increasing integer half of this inequality follows from equality at 1 and 2 by induction; negative e are immediate. Hence `Σ_bad e_A ≤ h+E`. By definition of e,

    Σ_bad |A| ≥ kh−2h−½h log₂ h−E.                        (6)

Let `S=Σ_good |A\J|`, the true spill of the chosen original representatives. Put `B=P(J)\A₀`, `b=|B|=M−m+h`, and

    Δ=W(b)+b−w(B)≥0.

Nonnegativity follows from the ordinary simply-rooted bound, since B is the complement of a union-closed family. Set `fhat(t)=(k+1)t−W(t)−M`. The exact binary colex reflection `W(M−t)=k(M/2−t)+W(t)` for `0≤t≤M` gives

    Δ=w(A₀)−fhat(m−h),  fhat(m)=f(m).                   (7)

This uses `fhat`, deliberately not `f(m−h)`, and therefore holds even if m−h crosses a power of two. All representatives give the exact decomposition `w(F)=w(A₀)+S+Σ_bad|A|`. By colex superadditivity `W(m)−W(m−h)≥W(h)` and BBE Lemma 9, `W(h)≥½h(log₂h−1)` for h≥1. The same resulting estimate for h=0 is immediate. From (6) and (7),

    S+Δ ≤ 2E+3h+½h log₂h−[W(m)−W(m−h)]
        ≤ 2E+(7/2)h.                                     (8)

At least m−h−S representatives have no exterior element. As A₀ is embedded using no exterior coordinates, `|F△A₀|≤h+2S`. Crucially (8) controls rare rows at the correct weight scale; multiplying their count by n would not suffice.

## 3. A rooted majority lemma with linear error

For any simply-rooted B with b>0 rows, `p=max_i |B_{i}|/b` (counting genuine whole-interval roots), put `Δ=W(b)+b−w(B)`. For a nonempty ground there is x such that

    b−|B_x| ≤ (26+4C) Δ.                                (9)

For self-contained constants, here is the hand derivation from Eccles and (3). Let `d` be any full down-compression. By [Eccles, §§4.1–4.2](https://arxiv.org/pdf/1311.2298#page=6), each row loses at most one coordinate. Hence `W(b)−w(dB)≤Δ`. The number of unchanged rows and the number of rows with entire lower shadow in B are each ≤Δ (Lemmas 4.3, 4.4). Their union, the bad rows in Eccles's sense, therefore has size ≤2Δ. The empty row, if present, has full lower shadow; write `u=1_{∅∈B}≤Δ`.

Choose one actual root of each nonempty row. Partition root labels into two classes greedily, each time placing an entire label's assigned mass into the lighter class. Assigned totals a,c sum to b−u, with `|a−c|≤pb`, so `ac≥[b²(1−p²)−2bu]/4`. For j=1,2 let B_j consist of every row with a root in the corresponding class, and include the empty row in both if present. These families are simply rooted and cover B: a subset of a j-rooted row retaining its chosen root is itself j-rooted. Any row in both has entire lower shadow in B (two different roots, or the empty row). Thus `|B₁∩B₂|≤Δ`. Eccles Lemma 4.9 yields `|dB₁∩dB₂|≤3Δ`.

By (3) there is a coordinate cube Q of at most 2b points with `|dB\Q|≤CΔ`. Compressions are monotone on families; the dB_j are downsets in dB with sizes at least a,c. Their restrictions to Q are still downsets. Harris–Kleitman gives

    |dB₁∩dB₂| ≥ [ac−CΔ(a+c)]/(2b)
                ≥ b(1−p²)/8−u/4−CΔ/2.

If the numerator of the first display is negative, the first inequality is immediate; otherwise use `(a−CΔ)_+(c−CΔ)_+≥ac−CΔ(a+c)` and `|Q|≤2b`. Combining and using `u≤Δ` shows `b(1−p²)≤(26+4C)Δ`. As `1−p≤1−p²`, this proves (9), including p=0. An alternative weaker `O(sqrt(MΔ))` here follows from Eccles's original Theorem 6.10 without (9), but would not give the linear final estimate.

## 4. Identify and align the actual colex extremizer

Return to B in P(J) from (7). If k=0 then m=1 and the only extremizer is `{∅}`. An original singleton family `{A}` has distance 0 if A is empty, otherwise 2≤2E. If B is empty for k>0 then m₀=M forces h=0 and m=M, and (8) directly compares F to the full J cube. Otherwise take x from (9) and `r=b−|B_x|`. The true x-root portion is `x+D_x`, with D_x a downset on `J\{x}`, and `|D_x|=b−r`. Perform a full down-compression of B **with x first**. Each X∈D_x enters the x-absent slice (or was previously there) on this first compression, because X+x∈B. As D_x is downward closed it remains in the compressed family throughout. Thus `D_x⊆dB`. The new dB still satisfies `W(b)−w(dB)≤Δ`, and (3) gives a coordinate-permuted origin colex segment G of b rows such that `|dB△G|≤2CΔ`. Therefore

    |D_x△G|≤r+2CΔ,         |G\D_x|≤r+CΔ.                 (10)

Take the first `b₀=M−m=b−h` rows H of that same G colex ordering, deleting exactly h. As `b₀≤M/2`, H has an unused coordinate of J. If x is already unused, put H′=H. If x is used, interchange x and any unused coordinate. The resulting colex H′ avoids x and has `|H△H′|=2 deg_H(x)≤2|G\D_x|`, because D_x has no x-containing row. Thus H′ is a genuine colex segment of b₀ rows in the remaining k−1 coordinates, not just an arbitrary shifted copy of the wrong size. These observations also cover b₀=0, as the empty segment has all coordinates unused.

Translations by x on families avoiding x preserve symmetric difference, so

    |B △ (x+H′)| ≤ r + (r+2CΔ)+h+2(r+CΔ)
                  = 4r+4CΔ+h.                            (11)

The complement of x+H′ in P(J) is exactly an embedded F_m by BBE. Equations (8)–(11) imply

    |F△F_m| ≤ 2h+2S+(104+20C)Δ
             ≤ [2C+(104+20C)(2+7C/2)] E.                 (12)

One may enlarge the numerical coefficient to at least 2 for the m=1 case. The constant is not intended as sharp; the dependence on E is.

## 5. The linear order cannot be improved

For k≥2 let J have k elements, x,y fresh, and take `F=P(J) ∪ {J+x,J+x+y}`. It is union-closed, with m=2^k+2. The BBE minimizer has the same pure cube and the two extra rows `J+x` and `(J−a)+x` for a∈J. Thus E=2 and the resulting distance is 2. No permutation can give distance zero: the first family uses k+2 coordinates, every minimizer uses exactly k+1. Tensor with a free cube on t coordinates. The new cardinality, both original and minimal weights' nontrivial part, the deficit E, and the displayed distance scale by 2^t: the canonical extremizer tensor a free cube is canonical, by the binary colex identity `I(2^t b)=I(b)×P(t)` with the t free bits least significant. Every positive-frequency coordinate now occurs ≥2^t times, whereas an extremizer omits at least one used coordinate of F. Equal family sizes give distance ≥2^{t+1}, achieved by the above swap. Hence the exact distance equals E=2^{t+1}; one may take E→∞ simultaneously with E/m→0.

## 6. Optional actual-family half-frequency corollary (not Frankl in general)

The extremizer F_m contains an entire (k−1)-cube. For k≥2 and E≤m/(4K), (2) and equal cardinalities give ≥3/4 density of the pure, union-closed subfamily of F on that (k−1)-coordinate subground. The following elementary dense-core criterion suffices: if `C⊆2^J` is union-closed of density ≥3/4 on a nonempty J, then any union-closed extension F containing C has a coordinate of J in at least half of F's rows.

Here are details to keep distinct the extra physical closure input. For every fixed exterior pattern take its projected J-fibre D. It is union-closed and satisfies `A∪C₀∈D` whenever A∈D and C₀∈C. Write ρ=|D|/2^|J|>0 and ε=1−|C|/2^|J|≤1/4. Rise D onto an upset U. In every interval `[A,u(A)]` no point except possibly A belongs to C: such a point B would belong to D by absorption and would violate disjointness of the rising intervals. Write d_A=|u(A)\A|, so `Σ(2^{d_A}−1)≤ε2^|J|`.

For any upset U, its uniform point Y is the union of two coupled full-cube uniform points: expose its coordinates in sequence. At each conditional prefix of positive probability the upset gives a presence probability q∈[1/2,1]; choose a pair of Bernoulli-half bits whose union has probability q. The two complete rows are each uniform products, as their one-bit conditionals given the entire joint past are fixed Bernoulli-half. Their union has the desired law. Closure plus the union bound gives `|U\C|≤2ε|U|`. Therefore the fraction z of changed rows in D is ≤2ε. For ρ≤1/2, Jensen on changed rows gives `avg d_A≤z log₂(1+ε/(zρ))≤2ε log₂(1+1/(2ρ))≤(1/2)log₂(1/ρ)`. The upset U's mean size is at least `|J|/2+(1/2)log₂(1/ρ)` by applying the downset weight bound to its bitwise complements. Consequently avg_D |A|≥|J|/2. If 1/2≤ρ<2/3, the family complement of U is a downset, so the total excess of U over |J|/2 per member is at least `2^|J|·(1−ρ)log₂(1/(1−ρ))/2≥2^|J|/4`; the last inequality is the concavity bound on [1/3,1/2]. This pays all downward displacement because `Σ d_A≤ε2^|J|`. For ρ≥2/3, BBE Corollary 11 gives the same mean bound for D directly; equality ρ=2/3 cannot occur in a binary cube. Average over all nonempty exterior fibres to get the criterion. When k≤1, any nontrivial F with ≤2 rows has a half-frequency coordinate directly.

It follows that a hypothetical Frankl counterexample must have `w(F)−f(m)>c m` for an absolute c>0. This excludes a full neighbourhood of the exact minimum at all cardinalities, not the high-excess families. No claim is made to resolve the half-frequency conjecture.

## Status and priority limits

The original BBE exact minimizer and its uniqueness, Reimer's disjoint rising intervals, Eccles's bad-row compression bounds, Harris–Kleitman, and the full EKL 2018 theorem are substantive prior inputs. The steps specific to this proof are the selection/projective localization followed by a second exterior-first rise, the rare-row weight account and dyadic-deficit comparison, and the second compression/truncation/coordinate alignment, together with the dimension-free rooted reduction. Targeted literature searches located the 2013/2016 Eccles partial stability theorem and the general EKL stability theorem but not a published statement identical to (2). This is not an exhaustive priority certification. The author preprint describes qualitative stability as a direction without a specific conjecture; do not call (2) another separately numbered conjecture. The stronger theorem and the half-frequency corollary are not part of the already verified sixteen-module Eccles positive Lean endpoint. Independent mathematical audit and separate formalization are required before an external claim.
