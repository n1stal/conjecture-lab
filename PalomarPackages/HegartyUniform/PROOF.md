# A uniform one-sided dilate bound and bounded stability of 4-sum-free sets

**Jaime Nistal, with OpenAI Codex (AI research and formalization)**

## Abstract

For every finite set $A\subseteq\mathbb Z_{\ge0}$ containing zero, we prove the absolute bound

$$|(4A-A)\cap\mathbb Z_{>0}|\ge4|A|-18433.$$

This resolves the one-sided sum-of-dilates question raised in Remark 5.2 of Hegarty–Ognissanti (arXiv:2611.41617v1). Using Eriksson's sharper published mixed-dilate constant gives the numerical bound $2593$. The self-contained proof with constant $18433$ is completely checked by Lean 4, including the underlying mixed-dilate theorem. The new induction also works for general integer $k\ge2$ whenever a mixed-dilate bound exists.

As a corollary, we prove Hegarty–Ognissanti's bounded symmetric-difference stability conjecture (Conjecture 1.3). The quantitative upgrade from their established asymptotic Theorem 1.2 is checked in Lean with the cited prior asymptotic theorem as an explicit hypothesis. We do not claim to have formalized the prior theorem.

## Prior results and attribution

1. Peter Hegarty and Damiano Ognissanti, [On $k$-sum-free subsets of $\{-n,\ldots,n\}$](https://arxiv.org/abs/2611.41617v1), Remark 5.2, Conjecture 1.3, Theorems 1.2 and 5.1. Their one-sided error bound is $O(s^{4/5})$ where $s=\max A$.
2. Lluis Eriksson, [Adaptive Hybrid Two-Set Dilate Bounds …](https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/versions/v1/), AIRR record ARR-2026-57BP7YTQM8956TRP v1, 1 December 2026, Theorems 2.1 and 3.1. The mixed-dilate theorem gives $D_4=864$; its one-sided bound is $O(\log s)$ and the absolute bound is left open. We credit Eriksson for mixed-dilate bounds and the window contraction idea. Our new argument sums all violated windows, tracking the singleton first prefix, to close a constant induction. Our self-contained mixed-dilate proof reproduces the weaker fixed-step constant.

## Theorem 1 (uniform deficit)
For every finite A⊂ℕ with 0∈A, |(4A−A)∩ℤ_{>0}|≥4|A|−18433 by the self-contained proof below, or ≥4|A|−2593 using Eriksson's D4=864. We first prove the general bound: for any integer k≥2 and a mixed-dilate constant D≥1, |(kA−A)∩ℤ_{>0}|≥k|A|−kD, then sharpen the k=4 constant.

Proof. Put n=|A|, s=max A, P(A)=|(kA−A)∩ℤ_{>0}|, d(A)=kn−P(A). Induct strongly on n. If s=0, A={0} and d=k≤kD. Otherwise s≥1. For real θ in [0,(k−1)s/k), partition A into low A1=A∩[0,θ], window A2=A∩(θ,θ+s/k], and high A3=A∩(θ+s/k,s]. A3 contains s, A1 contains 0 and omits s, and d(A1)≤kD by induction. All positive elements of kA1−A1 are ≤kθ, whereas all elements of kA3−A are >kθ≥0. These two disjoint subsets of the positive dilate imply
P(A)≥P(A1)+|kA3−A|≥P(A1)+k|A3|+n−D,
hence d(A)≤d(A1)+k|A2|−n+D.

Suppose d(A)>kD. Choose k windows with θ_j=js/k for j=0,…,k−2, and θ_{k−1}=(k−1)s/k−1/2. They all have valid θ; last is ≥0 since k≥2 and s≥1. First k−1 disjoint; last overlaps their union in length 1/2 (at most one integer) and every window excludes 0 and s. Thus if N_j counts A in j-th window, ΣN_j≤n−1. But θ_0=0 gives d(A1)=k, so kN_0>n+kD−k−D. For j≥1 induction gives kN_j>n−D. Adding all k strict inequalities yields kΣN_j>kn−k, contradiction. QED.
Novel step: preceding logarithmic proof used one least-populated window and iterated. Our sum over all violated windows preserves the special singleton prefix for the first window, making the induction close with constant.

### Sharper constant for k = 4

Use the same windows with scaled integer thresholds t = 4θ = 0, s, 2s, 3s−1. For the last window, the high part is exactly {s}, because it contains the integers a ∈ A satisfying 4a > 4s−1. Consequently its mixed-dilate lower bound is exact with loss 4: |4{s}−A| = |A|. Let D ≥ 4 be a mixed-dilate constant and induct instead with C = 3D+1. If d(A)>C, the four window inequalities give, using integrality,

- 4N₀ ≥ n+C−4−D+1 from the singleton prefix;
- 4Nⱼ ≥ n−D+1 for j=1,2 by induction;
- 4N₃ ≥ n−4+1 by induction and the singleton high part.

Their sum gives 4ΣNⱼ ≥ 4n+C−3D−4 = 4n−3, contradicting ΣNⱼ ≤ n−1. This proves the stronger bound 3D+1 = 18433 for D=6144 (or 2593 from D=864). QED.

### Mechanical verification

The proof is formalized in `HegartyOneSided.lean`; `HegartyMixed.lean` proves the mixed-dilate input without assumptions; `HegartyUniform.lean` then proves both the unconditional one-sided bound and its shifted-threshold corollary. `HegartySharper.lean` proves the improved constant 18433; the selected registry statements in `Solution.lean` are the existential absolute bound and this improved explicit quantitative version. The original constant 24576 is retained as a valid simpler threshold bound within the stability proof. Lean uses exact integer thresholds $t=4\theta$ and windows $t=0,s,2s,3s-1$, equivalently a last shift of $1/4$ rather than $1/2$ for $k=4$.

## Self-contained coarse mixed-dilate theorem (known input, independent rederivation)
For finite ∅≠X⊆Y⊂ℤ, |4X−Y|≥4|X|+|Y|−6144. This follows from Eriksson's more general published theorem; reproduce simpler fixed-step proof for self-contained Lean.

Normalize translation and scale so minY=0 and Y contains an odd member; possible unless |Y|=1 by repeatedly dividing a nonzero even set by2. These operations preserve all cardinalities and subset relation. Partition nonempty Y into m∈{2,3,4} residue classes Y_j=r_j+4Y'_j, and X_j=X∩Y_j=r_j+4X'_j; X'_j⊆Y'_j. Distinct j yield disjoint outputs 4X−Y_j. Elementary 1D sumset cardinal lower |U−V|≥|U|+|V|−1 for nonempty U,V follows from ordered increasing chain. Thus |4X−Y_j|=|X−Y'_j|≥|X|+|Y_j|−1. Summation gives base coefficient c=2, D=2, with singleton immediately satisfying every later bound.

Suppose globally |4X−Y|≥c|X|+|Y|−D for 2≤c≤4−1/5; improve to c+1/5 with D'=max(2D,12).
1. m=4: simple residue sum gives 4|X|+|Y|−4.
2. Some |X_j|≤|X|/5. Then X*=X\X_j nonempty and X*⊆Y*=Y\Y_j. Outputs from Y_j and Y* disjoint. Old lower bound on X*,Y* plus elementary bound for 4X−Y_j yields ≥(c+1−c/5)|X|+|Y|−D−1 ≥(c+1/5)|X|+|Y|−D'.
3. Every |X_j|>|X|/5, and every Y'_j meets all four residues (FD). Then |4X−Y_j|≥|4X_j−Y_j|=|4X'_j−Y'_j|≥4|X_j|+|Y_j|−4; sum, since m≤3, gives required.
4. Every |X_j|>|X|/5, but one Y'_j not FD. Claim |4X−Y_j|≥|4X_j−Y_j|+min_h|X_h|. Otherwise for every h, the translated set (r_h−r_j)+4X'_h−y for any fixed y∈Y'_j has cardinal |X_h| larger than the total new output set outside 4X'_j−Y'_j, so intersects the latter. Reduction mod4 gives y'∈Y'_j with y' ≡ y−(r_h−r_j). Thus residue mask of Y'_j closed under all such shifts. Some r_h−r_j odd (Y contains 0 and an odd member), generating Z4, so nonempty mask is all residues, contradiction. Apply old bound on X_j⊆Y_j and X*⊆Y*, add >|X|/5 expansion on first output. Coefficient c+1/5, cost 2D.
Ten steps from c=2 reach c=4, D0=2, D1=12, D10=6144. Axiom-free except standard finite set/order theory. This bound is weaker than Eriksson 864 but suffices.

## Complete mathematical corollary: Conj1.3 (simplified source bridge)
We use only Hegarty–Ognissanti's already established Theorem 1.2 (asymptotic stability) and elementary arguments, not their extensive case-exclusion LP certificates. Statements of O(1) below are uniform over all maximum S. Fix n sufficiently large and maximum 4-sum-free S; reflect as needed so |SΔtemplate|=o(n). Let P=S∩ℤ_{>0}, N=−(S∩ℤ_{<0}); 0∉S. Let L=[1,n/8), M=[n/8,n/4], Q=(n/4,n/2], T=(n/2,n], all integer intervals. For X=P,N denote l_X,m_X,q_X,τ_X counts by interval, g_X=|T\X|. Then τ_X=|T|−g_X. Asymptotic closeness gives g_P,g_N=o(n), P∩M includes n/32−o(n) points of core I=[n/8,5n/32], and each X∩T meets all four residue classes mod4 for large n. If b∈N∩M, map each x∈P∩I to t=4x+b. Then t∈T (5n/8≤t≤7n/8), t∉P because 4x=t−b; injection gives g_P≥n/32−o(n), contradiction. Hence m_N=0 eventually, m_P>0.

Elementary inequalities (quantitative versions of original Lemmas 6.1(a), 6.5(a), and 6.2):
(i) l_P+l_N≤(g_P+g_N)/4+O(1). Choose residue j with |P∩T_j|+|N∩T_j|≥(τ_P+τ_N)/4. Both sets nonempty. Their difference D has ≥(τ_P+τ_N)/4−1 elements, all multiples4 in (−n/2,n/2). D is disjoint from 4(P∩L) and −4(N∩L) by 4-sum-freeness; these two sets also disjoint. Count available multiples4 = n/4+O(1), substitute τsum=n−gsum+O(1).
(ii) q_X≤g_X/2+O(1). Let A_j=X∩T_j. The sets (A0+A0)/4,(A2+A2)/4,(A1+A3)/4 lie in Q and are disjoint from X, each individually. By ordered 1D sumset lower, largest has cardinal ≥ max(2|A0|−1,2|A2|−1,|A1|+|A3|−1) ≥ τ_X/2−1. Since |Q|=n/4+O(1), claim follows.
(iii) For any nonempty Z⊆P∩M with u=minZ, write A=Z−u. Every element of 4Z−Z is outside P. Values >n/2 lie in T and are ≤n−u. Our one-sided deficit bound C implies count of these values ≥4|Z|−C−max(0,floor(n/2)−3u): shifting threshold from 0 to K removes at most max(0,K) integers. Hence |Z|≤g_P/4+κ(u)+C/4 with κ(u)=max(0,(n/2−3u)/4) for u≥n/8. The stronger bound |Z|≤(g_P−γ_u)/4+κ(u)+C/4 holds with γ_u=count T\P above n−u.

The template itself is feasible by original paper, cardinal 33n/32+O(1), so |S|≥33n/32−O(1). Summing (i),(ii), τsum relation, m_N=0 yields
m_P≥(g_P+g_N)/4+n/32−O(1). (★)
Set a=min P∩M. (iii) with Z=P∩M yields m_P≤g_P/4+κ(a)+O(1), κ(a)≤n/32. Comparing implies g_N=O(1), q_N=O(1) by (ii), κ(a)=n/32−O(1), hence a=n/8+O(1).

Show g_P=O(1) by adapting original §7:
1. Use stronger (iii) with γ_a to get γ_a=O(1) from (★). Since a≥n/8, interval above n−a contains Θ(n) points, so P∩T contains some point there, and its maximum σ2 satisfies n−σ2=O(1); σ1=min P∩T exists. Write g1 missing T below σ1, g2 missing between σ1,σ2, g3 missing above σ2, sum g_P. Thus g3=O(1), σ1=n/2+g1+O(1).
2. For x∈P∩L, t=σ2−4x is positive and outside N by 4-sum-freeness (4x=σ2−t). All but O(1) t are >n/2, because σ2=n−O(1) and x<n/8. Distinct images ⇒ l_P≤g_N+O(1)=O(1).
3. From |S| lower, (ii), (iii) upper and τsum, derive l_P+l_N≥gsum/4−O(1), so l_N≥(g1+g2)/4−O(1). For x∈N∩L, t=σ1+4x>n/2 is outside N (since −4x=σ1−t). Distinct; only g1/4+O(1) x may give t>n as σ1=n/2+g1+O(1). Thus l_N≤g_N+g1/4+O(1). Compare ⇒ g2=O(1).
4. Analogously from |S| lower, (i),(iii) upper, q_N=O(1), derive q_P≥g_P/2−O(1)=g1/2−O(1). Put A=P∩T, B=P∩Q. A has endpoints σ1,σ2 with g2 holes inside. Elementary dense interval sumset lemma: if Z⊆[α,β] misses h, then Z+Z⊇[2(α+h),2(β−h)]. Indeed for t in interval, there are ≥2h+1 admissible u with u,t−u∈[α,β], at most 2h spoiled by holes. Thus A+A contains [2σ1+2g2,2σ2−2g2]. Since 4B disjoint from A+A, B is covered by B1=B∩(n/4,(σ1+g2)/2) and B2=B∩((σ2−g2)/2,n/2]. If forbidden interval empty, σ2−σ1<2g2=O(1), contradict original asymptotic P∩T nearly full. B2=O(1) because σ2=n−O(1), g2=O(1). Hence |B1|≥g1/2−O(1), and underlying interval has g1/2+O(1) integers, so has O(1) holes. If underlying B1 interval empty or size O(1), g1=O(1) directly. Otherwise dense interval sumset lemma on B1 gives B1+B1 containing every integer of [n/2+O(1), n/2+g1−O(1)]. (Endpoints differ from stated reals by O(1).) Since 4(P∩M) disjoint from B1+B1, only O(1) members of P∩M can lie in [n/8,n/8+g1/4]. Let Z denote remaining points above this threshold; nonempty eventually by (★), which gives m_P≥n/32−O(1). Then (iii) gives
m_P≤g_P/4+max(0,n/32−3g1/16)+O(1).
Comparing with (★) forces g1=O(1): first the max must be positive eventually, then subtract n/32 and get bound on 3g1/16. Therefore g_P=O(1).

Finally (i),(ii) give all l,q counts O(1); m_N=0. For y∈P∩M above θ=(n/2+a)/4=5n/32+O(1), map 4y−a∈T\P injectively, so P∩M outside I contains only O(1) members. From (★), m_P≥n/32−O(1), while |I|=n/32+O(1), hence I\P has O(1) members. Both edge intervals have O(1) missing. Altogether |SΔtemplate|=O(1). For finite remaining n bounded by fixed threshold, enlarge constant to maximum finite symmetric difference. Reflection yields exact Conj1.3. QED.

## Verification scope

The comparator targets `HegartyOgnissanti.remark_5_2` and `HegartyOgnissanti.explicit_uniform_bound` are unconditional theorems. The additional theorem `HegartyOgnissanti.conjecture_1_3_from_prior_asymptotic` formalizes the entire new quantitative stability argument with the published Hegarty–Ognissanti asymptotic theorem expressed as an explicit hypothesis, not a new axiom. This prior theorem is mathematical input from the cited source, not a theorem mechanically verified in this package.

All solution modules compile on Lean 4.36.0 with warnings as errors, and audit to `propext`, `Classical.choice`, and `Quot.sound` only. The separate `Challenge.lean` contains the intentional comparator placeholders. No solution theorem uses `sorry` or a custom axiom.
