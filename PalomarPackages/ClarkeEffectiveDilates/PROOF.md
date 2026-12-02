# Effective dilations for order-two symmetries

## Results and provenance

The v2 development additionally proves a complete mathematical resolution of Conjecture 8.5, reducing it to the already-published Corollary 4.4 by an explicit twisted lattice bipyramid construction. The new geometric realization and the precise implication from Corollary 4.4 are strictly Lean-verified; Corollary 4.4 itself is not newly formally established here. The standalone proof of the entire coefficient inequality consequently remains relative to that credited prior theorem. See Section 4.

Oliver Clarke, *The equivariant Ehrhart theory of polytopes with order-two symmetries: Part II*, [arXiv:2610.17988v1](https://arxiv.org/html/2610.17988v1), Conjecture 8.7 asks whether effectiveness of the equivariant Ehrhart numerator is preserved by every positive integral dilation. The paper explicitly identifies all even dilations as already known, via Stapledon's Corollary 7.14. We prove the remaining odd case in full, with a proof that uses only dominance of integer power series. Consequently Conjecture 8.7 follows, crediting Stapledon for the complementary case. We also independently prove all dilations when the positive eigenspace dimension is at least the negative one. The other eigenspace regime is already effective by Clarke's Corollary 4.4.

Question 8.8 asks which sets of odd effective dilation factors can arise, suggesting the two possibilities empty or all odd positive integers. The suggested dichotomy is false: Clarke's own Example 5.6 has effectiveness precisely at all dilation factors at least two. In particular its odd effective set is {3,5,7,...}. We do not claim the complete classification of all realizable sets.

## 1. Odd Veronese dominance

Let p and q be the dimensions of the +1 and -1 eigenspaces, with p+q=n+1 for a full n-dimensional polytope at height one. Let E and F be the generating series for lattice points and fixed lattice points in successive dilations. The values of the equivariant numerator on the identity and involution are respectively

    D=(1-t)^(p+q) E,    T=(1-t)^p (1+t)^q F.

The two irreducible-character multiplicities of a coefficient are (D_i+T_i)/2 and (D_i-T_i)/2, by the two-character table. Since the numerator is representation-ring-valued (source Proposition 2.5), the multiplicities are integers and effectiveness is equivalent to D_i >= |T_i| for all i.

For m>0 define V_m(sum f_i t^i)=sum f_(mi) t^i. Dilation by m replaces E,F by V_m(E),V_m(F). For any power series A, V_m(t^m A)=t V_m(A); therefore polynomial factors in t^m pass through V_m with t^m replaced by t. Let G_m(t)=1+t+...+t^(m-1). For odd m,

    1-t^m=(1-t)G_m(t),
    1+t^m=(1+t)G_m(-t).

This gives the exact identities

    D_m=V_m(D G_m(t)^(p+q)),
    T_m=V_m(T G_m(t)^p G_m(-t)^q).

Write A >=abs B for coefficientwise A_i >= |B_i|. This relation is multiplicative: apply the triangle inequality to each finite coefficient convolution and compare every product of absolute values. It is also preserved by V_m. Since G_m(t) >=abs G_m(-t) and G_m(t) is coefficientwise nonnegative, D >=abs T implies D_m >=abs T_m. This proves the missing odd-dilation case, without needing a polynomiality assumption or any bound on dimension or dilation factor.

The proof is formalized for arbitrary integer power series in VeroneseCore and VeroneseOdd, then transported to actual lattice-point counts in VeroneseActual.

## 2. Independent doubling argument and all positive dilations

Write H=(1-t^2)^p F. If p>=q, then H=(1+t)^(p-q)T. For doubling,

    D_2=V_2((1+t)^(p+q) D),
    T_2=V_2((1+t^2)^q H).

From D >=abs T and nonnegative factors, the series (1+t)^(p-q)D dominates H; multiplication by (1+t)^(2q) dominates multiplication by (1+t^2)^q since (1+t)^2-(1+t^2)=2t. Thus D_2 >=abs T_2. Iterating powers of two and the odd case proves the all-dilation theorem for p>=q. The independent argument also works when H is nonnegative even if p<q: T=(1+t)^(q-p)H, so multiplication by (1+t)^(p+q) sends D to a series dominating (1+t)^(2q)H. Nonnegativity of H persists under every dilation by the geometric factorization of 1-t^(2m). The source already proves nonnegative H in Lemma 8.1, but this geometric fact is not assumed in the selected Lean odd or p>=q theorems.

## 3. Exact genuine polytope counterexample to the suggested dichotomy

Use the eight vertices from Example 5.6 (coordinates include height):

    (1,0,0,0,0,0,1), (0,0,0,1,0,0,1),
    (0,0,1,0,0,0,1), (0,0,0,0,0,1,1),
    (0,1,0,1,1,0,1), (1,1,0,0,1,0,1),
    (0,0,1,1,1,0,1), (1,1,0,0,0,1,1).

The involution swaps the two triples of spatial coordinates; height is fixed. Its eigenmultiplicities are p=4,q=3. The vertex set is invariant, the rays span the entire real 7-space, and all heights are one. The polytope is the convex hull of the eight vertices. Its cone section at positive integer height k is exactly the k-th dilation. All these statements, including finiteness of each lattice-point section, are verified in Lean. The polytope is credited to Clarke; the theorem about its complete dilation set is new.

The relation -v0+v1-v4+v5=0 permits a disjoint partition of the cone into two simplicial cones: delete v0 when coordinate z0<=z1, and delete v4 when z0>z1 with v0 coefficient strictly positive. In each side, the inverse of the basis matrix has integral entries after scaling by 2. The two half-open fundamental residue points on the first side are (0,...,0) and (1,1,1,1,1,1,3); on the second side they are (1,0,0,0,0,0,1) and (2,1,1,1,1,1,4). Direct normal-form algebra proves every integer cone point has exactly one representation as a residue plus a nonnegative integer combination of the respective seven rays. Their heights are 0,3,1,4. Thus

    E(t)=(1+t+t^3+t^4)/(1-t)^7.

For the fixed cone, symmetrizing the vertex rays gives four generators, in three spatial coordinates and height:

    (1,0,0,2), (0,0,1,2), (1,2,0,2), (1,1,1,2).

The inverse basis matrix has integer entries after scaling by 4. Its four fundamental residues are (0,0,0,0), (1,1,1,3), (1,1,0,2), (2,2,1,5). Again Lean checks the exact unique representation of every lattice point. Consequently

    F(t)=(1+t^2+t^3+t^5)/(1-t^2)^4.

At m=1, the dimension numerator is 1+t+t^3+t^4 and trace numerator is 1-t+2t^2-t^3+t^4. The dimension coefficient in degree two is zero while the trace coefficient is two, proving non-effectiveness.

For arbitrary m, let B_s(x)=(x+1)...(x+s)/s! as a rational polynomial. The actual lattice count at height k equals

    e(k)=B_6(k)+B_6(k-1)+B_6(k-3)+B_6(k-4).

For k>=0 the fixed count at heights 2k and 2k+1 is respectively

    f(2k)=B_3(k)+B_3(k-1),
    f(2k+1)=B_3(k-1)+B_3(k-2).

The potentially negative arguments in these formulas only occur where the displayed product is zero; this is also verified, not assumed from the generating-function expression.

Apply the seven-order dimension filter (1-t)^7 and the trace filter (1-t)^4(1+t)^3. At coefficient r, use e(m(r-j)) or f(m(r-j)), interpreted as zero for j>r, multiplying by the respective coefficient of the filter at j. This is exactly the coefficient of D_m and T_m, by the power-series calculation in ClarkeSource.

For r>=7 both coefficients vanish: the dimension filter is a seventh finite difference of a degree-six polynomial; the trace filter kills the degree-three quasi-polynomial for odd factors, and degree-three polynomial for even factors. For the remaining 0<=r<=6, substitute m=2a+2 or m=2a+3 with a>=0 into both signed sums D_m[r]±T_m[r]. Each is a polynomial in a with nonnegative rational coefficients, as checked coefficient-by-coefficient by ring normalization and positivity in ClarkePositive.lean. These are exact identities for arbitrary natural a, not tests of a finite set of dilation factors. For illustration m=3 yields

    D_3=(1,106,728,1246,728,106,1)
    T_3=(1,0,26,0,26,0,1).

Hence the complete effective positive dilation set is {2,3,4,...}, giving the stated refutation of the suggested dichotomy.

## Formalization and scope

The three v1 selected theorems (retained in v2) are `ClarkeDilates.clarke_odd_dilates` (entire previously unknown part of Conjecture 8.7), `ClarkeDilates.clarke_all_dilates_p_ge_q` (direct all-factor proof in the only eigenspace regime allowing non-effectiveness), and `ClarkeDilates.clarke_example_effective_exact` (exact example and counterexample to the proposed dichotomy). Multiplicities are dimensions of nullspaces, represented as dimension minus Mathlib matrix rank. The source's coefficientwise characterization is used instead of constructing the abstract representation ring in Lean.

The model takes a finite set of integral homogeneous vectors, counts actual integral nonnegative linear-combination cone sections using Nat.card, and counts fixed points by literal matrix multiplication. The cone model agrees with ordinary dilations for a unit-height lattice polytope; for the specific example this is proved with the literal real convex hull. The formalization makes no dimension or polytope hypotheses in the general algebraic implication: its proof remains valid for any integer sequence entering the model. Finiteness is proved for height-one vertex sets. The selected theorem about the concrete example does not assume counts, positivity, or any geometric certificate. The proof uses standard Lean axioms only.

This is an AI-assisted mathematical proof and formalization led by Jaime Nistal. No human peer review or endorsement by the source author is claimed.


## 4. Conjecture 8.5: exact reduction to the balanced prior case

Let a lattice polytope P at homogeneous height one be invariant under a lattice involution σ, with eigenspace dimensions p and q in the homogenized space. Let E and F denote ordinary and fixed lattice-point generating series, h*=(1-t)^(p+q)E, H=(1-t²)^p F. The source Conjecture 8.5 asks coefficientwise (1+t)^(p-q)h* >= H if p>=q; if p<q the proposed inequality is h* >= (1+t)^(q-p)H.

Choose any lattice vertex v of P. In one larger lattice define the twisted lattice bipyramid

    Q = conv( (P,0), (v,+1), (σv,-1) )

with σ'(x,s)=(σx,-s). The two pyramids above and below P cover Q and meet exactly in P, since the segment between the two apexes meets base height zero at ((v+σv)/2,0) in P. This also follows exactly by grouping barycentric coefficients of the two apices; at any extra height w>=0, remove w times the upper apex, leaving a nonnegative combination of base vertices where the remaining equal apex weights combine their base projections. The lower half is analogous.

At nonnegative homogeneous integer height k, lattice points with extra coordinate +j or -j, for 0<j<=k, are in a bijection with the lattice points of (k−j)P, by subtracting j times the respective integral apex. The extra-zero section is kP. Consequently

    E_Q(t) = E_P(t) + 2 Σ_{k>=0} Σ_{j=1}^k |(k-j)P∩Λ| t^k
           = ((1+t)/(1-t)) E_P(t).

The dimension of Q grows by one, so h*_Q=(1+t)h*_P. Its involution preserves the original p-dimensional fixed eigenspace and adds one negative direction, thus p'=p,q'=q+1. All σ'-fixed lattice points necessarily have extra coordinate zero, where the section is exactly the original P. Therefore F_Q=F_P.

Iterate this construction r=p−q times when p>=q, choosing a lattice vertex at each step. The resulting invariant lattice polytope Q_r satisfies p'=q'=p, h*_{Q_r}=(1+t)^r h*_P, F_{Q_r}=F_P. Its involution trace numerator becomes (1−t)^p(1+t)^p F_P=(1−t²)^pF_P=H. The source already establishes effectiveness for every p<=q polytope (Corollary 4.4). Applying that theorem to Q_r, its ordinary numerator dominates its trace coefficientwise, giving (1+t)^r h*_P>=H as desired.

If p<q, source Corollary 4.4 already proves the original P effective, so h*_P>=φ_P(σ)=(1+t)^(q−p)H. Thus all cases follow.

This argument uses no new commutative algebra or asymptotic estimate. The new content is the exact suspension construction reducing an arbitrary involution eigenspace imbalance to the already-established balanced case while preserving F. Corollary 4.4 is a prior theorem credited to Clarke, not a new or postulated result. The actual cone construction, lattice-point bijections, count identities, matrix nullspace multiplicities, full-dimensionality, and literal convex hull bridge are now strictly Lean-verified. The selected v2 theorems are the unconditional geometric realization `ClarkeDilates.clarke_balanced_realization` and the exact theorem-level reduction `ClarkeDilates.clarke_conjecture_8_5_from_corollary_4_4`, the latter explicitly assuming the previously proved Corollary 4.4 as a universally quantified theorem. No unconditional standalone Lean proof of the final 8.5 inequality is claimed; the mathematical proof above uses the credited established theorem.

The source's fixed integral vector outside height zero is available for every valid model: choose any vertex v and take v+σv, a fixed integral vector of height two. The finite homogeneous generating set may include redundant lattice points; the literal convex hull and lattice cone are unaffected. The equality of the sum of the two actual real nullspace dimensions with the ambient dimension is also independently verified in BipyramidEigenTotal.
