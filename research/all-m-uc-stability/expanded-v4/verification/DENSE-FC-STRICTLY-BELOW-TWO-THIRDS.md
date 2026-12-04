# A dimension-free existential Frankl-complete density below 2/3

4 December 2026. Complete mathematical argument, independently audited by IDP Max. Source formalization not yet run; the prior archive's 3/4 uniform criterion is strict Lean-green and the 2/3 sharp uniform criterion is in exact source draft. This result is **existential**, not a below-2/3 uniform-average inequality (the latter is false). Not a solution of full Frankl.

Prior scope: Balla–Bollobás–Eccles proved the ambient 2/3 mean-weight result; Eccles (arXiv:1311.2298 §3–6) improved the ambient existence threshold below 2/3, Karpas (arXiv:1708.01434, 2017) improved that ambient threshold below 1/2. Our new criterion concerns **every union-closed extension of a specified dense core**, with abundance in the specified core, not the density of the whole extension. It uses the relative upper-ideal Harris refinement of Rodaro's localized average-size framework (arXiv:1208.5371v2, Theorem 3) and the verified hereditary/colex and simply-rooted stability lemmas in the private 33-module all-cardinality UC stability proof. Bounded targeted literature searches did not locate this exact all-extension density result, but do not establish priority. No external publication or outreach yet.

## Statement

Let C be a UC family of subsets of nonempty finite J, M=2^|J|. There is a universal epsilon>0 such that if |C|≥(2/3−epsilon)M, every finite UC extension F⊇C has a coordinate j in J appearing in at least half of F's members. There are no hypotheses on the external ground or the number of outside fibres.

Use constants S=Hered.scale and R=UCSizeStability.rootRate from the strict local stability results (both natural and ≥1). These give (i) every downset D⊆P(J) differs on either one-sided side from some ordered colex initial segment of size d by at most S[W(d)−w(D)], and (ii) every simply rooted B⊆P(J) has some y∈J for which at most R[W(|B|)+|B|−w(B)] rows fail to be rooted at y. Here W(d)=sum_{t=0}^{d−1} popcount(t). Put lambda=18+12S. For example choose any rational epsilon>0 with

    epsilon ≤ min(1/24, 1/(12 lambda), 1/[96(lambda+1)], 1/[72 R lambda]).

All forthcoming estimates hold uniformly in n=|J|. The constants are intentionally very conservative and not an advertised numerical advancement of Karpas's ambient result.

## Relative box ledger and almost saturated shifts

Suppose non-FC: a witness UC extension F with every j∈J of frequency <1/2. Then some actual projected fibre H on J has w(H)<n h/2, h=|H|>0, and H∨C⊆H. (The fibres partition F by equal exterior trace; C consists of pure marked sets.) Let G=C∪H, a=|G|. G is UC and H is an upper ideal of G. Let U=phi(G), V=phi(H) under the same rising map, and D_H=reflected V (lower). Let r_A=|phi(A)\\A|, δ=Σ_H r_A, and s=#rows with r_A>0.

The exact relative ledger established in RELATIVE-REIMER-SHARP-DENSITY.md gives

    a Σ_H 2^{r_A} ≤ M h,     n h=w(H)+w(D_H)+δ,
    w(D_H)≤W(h).

If h≥2M/3, BBE mean weight contradicts bad H. If a≥2M/3, the exact relative 2/3 proof (which only uses a, not C separately) likewise contradicts it. Thus

    (2/3−epsilon)M ≤ |C| ≤ a < 2M/3,    h≤a.

For h≤2M/3 we have W(h)≤(n−1)h/2 by the verified colex third-bound. Consequently bad mean implies δ>h/2. Since r+1≤2^r, a≥(2/3−epsilon)M and epsilon≤1/24 imply δ≤(M/a−1)h≤(1/2+3epsilon)h. Thus the nonnegative exact downset deficit d_H=W(h)−w(D_H)≤3epsilon h. Also 2^r≥2r for every positive integer r, and with r=0 separately:

    2δ−s ≤ Σ_H (2^{r_A}−1) ≤(M/a−1)h.

Hence s≥(1/2−3epsilon)h.

We also have W(h)>(n−1)h/2−3epsilon h. If h≤M/4, the obvious fixed-dimension colex bound 2W(h)≤(n−2)h contradicts epsilon≤1/24. If M/4<h≤M/2, put b=M/2−h≤M/4. Exact W_reflect on dimension n−1 yields

    (n−1)h/2−W(h) = (n−1)b/2−W(b) ≥ b/2,

using 2W(b)≤(n−2)b. Thus b≤6epsilon h≤3epsilon M. In all cases h≥M/2−3epsilon M. n=1 is separately trivial: |C|≥(2/3−epsilon)·2>1, so C contains singleton and full 2-cube; n≥2 below.

## A forced large absent pure trace unless h is near 2M/3

By hereditary edge stability, choose an ordering of J with |I(h)\\D_H|=|D_H\\I(h)|≤S d_H. Let y be its first, most significant coordinate. The initial colex segment of size h contains min(h,M/2) of the y-absent cube. Reflecting, the number L of holes in the y-present cube of V=phi(H) satisfies

    L := M/2−|V_1| ≤ (M/2−h)_+ + S d_H ≤ 3(1+S)epsilon M.

Write G_0,C_0,U_0 for the rows omitting y, and V_0 similarly. Every row of U_0 has its distinct original G row in G_0 because rise only adds elements. For a shifted H row A with phi(A) containing y:
- If A also contains y, its lower endpoint is a distinct hole in the y-present part of V. Indeed disjoint original intervals forbid A from being the upper endpoint of a different interval, and A≠phi(A). There are at most L such rows.
- Otherwise it is a y-absent original row whose image is y-present, so it contributes in addition to U_0.
There are at most |V_0| shifted rows with y-absent images. Therefore

    |G_0| ≥ |U_0| + s−|V_0|−L ≥ (a−h)+s−2L.

The latter follows from V⊆U and |U_1\\V_1|≤L. Since at most a−|C| of G's rows are not in C,

    |C_0| ≥ |C|−(1/2+3epsilon)h−6(1+S)epsilon M.

If |C_0|≥M/3, C contains a 2/3-dense pure cube configuration on J\\{y} and the sharp uniform 2/3 theorem already gives abundance in this nonempty smaller marked ground of the actual F, contradiction. Otherwise use |C|≥(2/3−epsilon)M and h≤(2/3)M to rearrange the inequality:

    h > (2/3−lambda epsilon)M,    lambda=18+12S.

Indeed M/3 < (1/2+3epsilon)h+(7+6S)epsilon M ≤ h/2 +(9+6S)epsilon M. Consequently

    |C △ H| = (a−h)+(a−|C|) ≤ (lambda+1)epsilon M.

So any bad fibre surviving the first dense-subcube test is itself almost as large as the maximal allowed 2/3 density, and almost the entire core C.

## Sharp linear colex bound across the third boundary

For all n≥0 and integers M/3≤c≤M, the exact inequality is

    2W(c)+M ≤ (n+1)c.                                     (Q)

Proof by strong induction on n. If c≥M/2, take b=M−c≤M/2. For n≥1, exact colex reflection gives 2W(c)=nM−2n b+2W(b)≤nM−(n+1)b, using 2W(b)≤(n−1)b, which is (Q). n=0,1 are immediate integer cases. Otherwise M/3≤c<M/2, n≥2, put q=M/4 and c=q+t. Then q/3≤t<q. W_top gives 2W(c)=(n−2)q+2W(t)+2t. The desired inequality exactly reduces to 2W(t)+q≤(n−1)t, the induction hypothesis for dimension n−2. No log continuity, no transcendental bounds or cutoff errors.

## Final genuine rooted stability argument

Set c=M−h (here M/3<c<(1/3+lambda epsilon)M). H UC means B=P(J)\\H simply rooted. Its exact ordinary root deficit is Δ=W(c)+c−w(B)≥0. Bad H gives w(B)>n c/2, and (Q) then pays

    Δ < W(c)−(n−2)c/2 ≤ (3c−M)/2 < (3/2)lambda epsilon M.

Apply the verified actual majority-root theorem: some x∈J has ≤RΔ rows of B failing to be rooted at x. In particular all B rows omitting x are among these. Thus H contains all but ≤RΔ points of the full pure cube P(J\\{x}). C differs from H by ≤(lambda+1)epsilon M rows, so C contains at least

    M/2−[(3/2)R lambda +lambda+1]epsilon M ≥ M/2−M/48−M/96 > M/3

rows from this smaller cube, by our epsilon choice. The 2/3 dense-FC theorem on J\\{x} gives abundance in F, contradiction. This proves the exact qualitative strict improvement to the density threshold for arbitrary extensions.

Independent audit: IDP Max verified all ledger, shift counting, one-sided colex near-half, exact (Q) and majority-root steps. The earlier uniform lower threshold remains sharp at exactly 2/3, so do not describe this as a below-2/3 uniform-weight theorem. Only the existential statement improves. Full general Frankl still open.
