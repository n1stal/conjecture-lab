# Relative upper-ideal weight and the sharp two-thirds uniform FC threshold

Private mathematical result, 4 December 2026. Independently audited by IDP Max. This is not a full Frankl resolution. The previously signed 3/4 dense-FC certificate remains unchanged; this stronger result currently has source-only Lean modules, not completed kernel replay.

## Relative weight theorem

Let G be a nonempty UC family of a sets in P(J), n=|J|, M=2^n. Let H be a nonempty upper ideal of G (if A∈H and A⊆B∈G then B∈H), size h. Let W(t)=sum of popcounts of integers 0,...,t−1. For every integer 0≤k≤n,
    a[(k+1)h] ≤ a[w(H)+W(h)]+2^k h.                             (1)
In particular, with k=ceil(log₂ a), this is
    w(H)/h ≥ k+1−2^k/a−W(h)/h.
Continuous version:
    w(H)/h ≥ log₂ a−(1/2)log₂ h.                              (2)

Proof. Apply one global Reimer/Balla–Bollobás–Eccles rising injection u:G→U, where U is an upset in P(J), the actual intervals [A,u(A)] are disjoint, and every B∈G with B⊆u(A) satisfies B⊆A. Define E=H↑, the union of ambient upper cones of H. By maximal native containment, u(H)=U∩E exactly; both U,E are upsets. Harris–Kleitman gives
    a|E|≤M h.
Every interval from A∈H lies in E, hence for r_A=|u(A)\A|,
    a Σ_H 2^{r_A}≤M h.                                          (3)
The bitwise complement of U∩E is a relative downset of size h, so its weight is at most W(h). Therefore
    n h≤w(H)+W(h)+Σ_H r_A.                                     (4)
For integers r≥0 and ell=n−k≥0, the exponential support line
    2^ell(r+1)≤ell·2^ell+2^r
holds (integer r−ell≥0 uses 2^j≥j+1; negative difference is trivial). Sum it over H, multiply by a, use (3), and combine (4):
    a·2^ell[(k+1)h]≤a·2^ell[w(H)+W(h)]+M h.
Cancel 2^ell, proving (1). For (2), ordinary log Jensen in (3) gives average r≤n−log₂a, while W(h)≤(h/2)log₂h by the downset edge-entropy bound.

This works directly for any two UC families C,D⊂P(J) with C∨D⊆D: G=C∪D is UC, D upper ideal in G. No density or equal-cardinality hypothesis is used in (1). For arbitrary law P supported on H, the weighted disjoint interval KL inequality also gives E_P(|A|+|J\u(A)|)≥H₂(P)+log₂(a/h); uniform P is the exact relative theorem above.

## Two-thirds theorem, all exterior coordinates

Let F UC on a finite ground, and J nonempty. Suppose pure core C=F∩P(J) has |C|≥(2/3)2^n. Then
    Σ_{A∈F}|A∩J| ≥ (n/2)|F|.                                  (5)
Consequently C is Frankl-complete with the **uniform** weights on its marked ground: every actual UC extension has a half-frequency coordinate in J.

Proof. Split F by each exact exterior trace outside J and strip that trace. Each resulting fibre D⊂P(J) is UC and C-stable. For G=C∪D, use H=D in the relative theorem. Write m=|D|; since |G|≥2M/3, taking k=n in (1) yields
    w(D)+W(m)≥(n−1/2)m.
If m≤2M/3, then W(m)≤(n−1)m/2: for m≤M/2 this is the standard downset half-coordinate bound; otherwise m=M/2+c, c≤M/6 and the standard BBE dyadic-third bound gives 2W(c)≤(n−3)c, so W(m)=W(M/2)+W(c)+c≤(n−1)m/2. The small exceptional n values follow directly (also covered by the formal arithmetic W_third_bound). Thus w(D)≥nm/2. If m≥2M/3 the original BBE ambient density/average theorem applies to D. Sum over all actual exterior fibres to obtain (5). This proof uses only integer counts, no probability coupling approximation, and is materially simpler than the independent earlier 3/4 proof.

A useful even shorter dense displacement derivation: (3), 2M≤3a imply 2 Σ_H 2^r≤3h; r+1≤2^r gives 2 Σ_H r≤h. Substituting in (4) is enough for the dense case.

## Optimality of the uniform-average threshold (NOT optimal FC existential threshold)

For every n≥3, put M=2^n, b=ceil(M/3), m=M−b. On n coordinates take the genuine canonical UC minimizer F=P(J)\(x+I(b)), where I(b) is the colex initial lower family on J\{x}. Size m, all n coordinates used. Since 3 never divides 2^n, m/M<2/3 and differs by at most 2/(3M).

The weight is W(M)−W(b)−b, hence mean strictly below n/2 iff
    W(b)−(n−2)b/2 > 0.
This excess is positive: n=2 gives 1, n=3 gives 1/2; for n≥4,
    b_n=2^{n−2}+b_{n−2},
    W(b_n)=W(2^{n−2})+W(b_{n−2})+b_{n−2},
so the same excess equals its value at n−2. The support assertion holds because the pure (n−1)-cube survives, and m>M/2 for n≥3, so the marked root coordinate also appears. These are not Frankl counterexamples (some actual coordinates are abundant); they rule out *any smaller universal density constant for the uniform marked average criterion (5)*, already taking the extension to be C=F itself. This sharpness is not a claim that every density <2/3 is non-FC.

## Provenance and verification boundary

Reimer's rising method and the BBE containment lemma/ambient two-thirds result are essential prior results: Balla–Bollobás–Eccles, JCTA 2013, DOI 10.1016/j.jcta.2012.10.005; author preprint https://www.igorballa.com/nov-30-UC.pdf. Rodaro's 2012 arXiv:1208.5371v2 §5 Theorem 3 already studies localized upper-ideal average via |H↑|/|H| and a rising-map containment identity; the exact relative factor |E|/M≤h/a is an immediate Harris bound on this ambient upset intersection. Credit the existing framework, not a new rising operator. A bounded search of Poonen/Vaughan/Morris/Pulaj FC-family literature and phrases 'dense two-thirds Frankl-complete' did not locate the exact all-extension uniform criterion, but this is not comprehensive priority clearance.

The strict original 3/4 result is archived in dense-fc-and-stability-paper-v3-20261204.tar.gz (all 38 sources and receipts). This note's stronger 2/3 and relative integer theorem currently have source-only modules DenseFCRelative.lean, DenseFCTwoThirds.lean, DenseFCSharp.lean. Do not state strict proof or publication until those concrete declarations replay successfully. No full Frankl resolution here.
