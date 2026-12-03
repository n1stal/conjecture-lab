# Sharp excess-three setting count for algebraically saturated equality facets

3 December 2026. New grouped theorem for the Bell outcome-equality investigation.
This is not the general lower quantum-violation conjecture (Gill N17).
The companion two-excess theorem excludes Q=NS=S above the local bound
when min(m_A,m_B)≤k+2, in arbitrary commuting Hilbert space. The construction
here proves the setting-count obstruction is sharp as a universal bound,
already for projected proper facets and each k≥12.

## Theorem

For each integer k≥12 there is a signed raw-equality functional with common
alphabet of k outputs, m_A=k+3 and m_B=k+64 settings, whose classical
equality polytope has dimension m_A m_B and whose maximizing face has
dimension m_A m_B−1. Its local optimum is k−1, while its physical quantum,
nonsignalling and algebraic optima all equal k. The quantum optimum is
attained by a real four-by-four maximally entangled pure state with grouped
orthonormal projective measurements. Consequently the smallest excess
min(m_A,m_B)−k that permits algebraically saturated non-coordinate equality
facets is exactly 3 for every k≥12. No claim here about ordinary Bell facetness
or the optimal threshold for 3≤k<12.

## 1. The exact signed matrix

Let C be k distinct anchor labels. Choose three pairwise disjoint palettes
P_0,P_1,P_2⊂C, each of size four. Let T=P_0×P_1×P_2; its 64 elements are
triples of distinct labels, one from each palette. Give the anchor complete
graph a tournament orientation, denoted i→j, with at least one vertex having
both an incoming and an outgoing edge. For example, use the increasing
orientation except reverse the edge 0,2.

The Alice settings are anchors A_i (i∈C) and extras E_p (p=0,1,2).
The Bob settings are anchors B_i (i∈C) and blockers Z_t (t∈T).
Set the following signed raw equality coefficients:
- +1 for (A_i,B_i);
- −1 for (A_i,B_j) with i→j (the opposite cell is zero);
- −1 for (E_p,B_i) if i∉P_p, and zero otherwise;
- −1 for (A_i,Z_t) if i∉{t_0,t_1,t_2}, and zero otherwise;
- −1 for all (E_p,Z_t).
There are no other cells. The algebraic bound is the number of positive
coefficients, S=k.

## 2. Local optimum

If all tests pass, positive consistency and oriented negative clique
comparisons give A_i=B_i with pairwise distinct colours. Relabel outputs
globally so they equal i. Each extra E_p must output a label e_p∈P_p. Each
blocker Z_t must output some t_p. But Z_e, for the tuple of extra choices,
must differ from all three e_p, impossible.

Conversely, choose synchronized distinct anchor labels. Let extras output
any tuple e∈T. Every blocker Z_t with t≠e can use a label t_p≠e_p;
the palettes are disjoint, so it differs from all extras. Let Z_e output
one of its three labels, failing exactly the associated extra--blocker
test. Hence the local optimum is k−1.

In the sequel a tight word means a deterministic assignment failing exactly
one active test. Every such word has score k−1. The construction of every
word used below is explicit and independently replayable.

## 3. Actual perfect quantum strategy on ququarts

Use the normalized real state (1/2) Σ_{r=0}^3 |r,r⟩. Both anchor measurements
are deterministic, output i at setting A_i or B_i. For the three extras,
use these three mutually unbiased real orthonormal bases (rows, normalized
respectively by 1,2,2):
    I_4;
    [ 1  1  1  1;  1 -1  1 -1;  1  1 -1 -1;  1 -1 -1  1];
    [-1  1  1  1;  1 -1  1  1;  1  1 -1  1;  1  1  1 -1].
For each extra p the row labels are the four elements of P_p.

For a blocker t, let v_p be the normalized ray of extra p with label t_p.
Every pair has real overlap σ_pq/2 with σ_pq∈{−1,+1}. In R^4 the three
unit vectors
    u_0=(0,1,1,0)/√2,
    u_1=(1,0,σ_01,0)/√2,
    u_2=(σ_12,σ_02,0,0)/√2
have exactly the same full Gram matrix. Hence the linear map v_p→u_p
is a well-defined isometry on their span: the squared norm of every real
linear combination is its coefficient quadratic form in that Gram matrix.
Extend it to an orthogonal transformation O of R^4 by adjoining
orthonormal bases of the two orthogonal complements. This is valid
whether the three rays are independent or dependent.

The blocker uses the orthonormal basis O^T e_r, assigning outputs t_0,t_1,t_2
to rows r=0,1,2, and t_0 again to r=3. Each selected extra ray v_p is
orthogonal to the blocker basis ray r=p because u_p has its pth coordinate
zero. It is also orthogonal to row3, since every u_p has last coordinate
zero. The exact Born probability for any pair of real normalized basis
rays v,w under the stated maximally entangled state is (v·w)^2/4.
Therefore every extra--blocker negative comparison is perfect, including
the repeated label t_0. The other negative comparisons have disjoint
output supports, positive anchor consistency is exact, and all reported
probabilities are normalized and nonsignalling.

For concrete reproducibility, exact_projectors.py generates an integer
orthogonal basis for each of the 64 blockers with nonzero row norms,
each row p orthogonal to selected extra ray p and row3 orthogonal to all
three. The integers lie in {-1,0,1}; no floating numerical optimization.
The analytic Gram construction already proves existence; the finite
certificate makes the physical witness literal.

## 4. Full projected facet proof (analytic normal elimination)

Let U be a real coefficient matrix constant equal H on all tight words.
We prove U is proportional to the signed W above. Write D=Σ_i U(A_i,B_i).

**Anchor-clean choices.** For a fixed blocker Z_t and any two labels
t_i,t_j, choose the extra tuple e with e_i≠t_i and e_j≠t_j (possible
because each palette has four labels). Then t≠e. In a tight word with
sole failure at Z_e, vary only Z_t between its two available labels.
Because anchors are distinct and synchronized, just its two zero-coefficient
anchor cells change equality, and no extra equality changes. Consequently
U(A_{t_i},Z_t)=U(A_{t_j},Z_t)=:b_t. Let B=Σ_t b_t.
For any e, set Z_e=e_p, failing only E_p--Z_e. Every tight word of this
form gives
    H = D+B+ Σ_p U(E_p,B_{e_p}) + U(E_p0,Z_e)
where p0 denotes the chosen failing extra. In particular the last
coefficient is independent of p0.

For any p and j∉P_p, make extra E_p output j, fail exactly its forbidden
anchor test; other extras independently choose own palette labels.
Every blocker can use its P_p tag, since none of the extras output any
P_p tag (disjoint palettes, j outside P_p). Its allowed anchor contribution
remains b_t. Thus, while varying the other extras,
    H=D+B+Σ_{q≠p} U(E_q,B_{e_q})+U(E_p,B_j).
This forces U(E_q,B_i)=α_q independent of i∈P_q for each q (pick p≠q);
a forbidden j exists for every p. Put Γ=H−D−B−Σ α_p. Then
    U(E_p,Z_t)=Γ,
    U(E_p,B_j)=Γ+α_p for j∉P_p.
For t and j∉{t_p}, take extras equal t and Z_t=j; every other blocker
uses an available own tag. Exactly the forbidden anchor--blocker test
(A_j,Z_t) fails. Hence
    U(A_j,Z_t)=Γ+b_t.

Add ΓW to U; call the residual V. Since W has score k−1 on every tight
word, V is still constant there. Outside the anchor block its coefficients
are now exactly α_p at every (E_p,B_i), b_t at every (A_i,Z_t), zero
at every (E_p,Z_t). Thus the residual score is
    Σ_ij V(A_i,B_j) [A_i=B_j]
    + Σ_p α_p # {i:B_i=E_p}
    + Σ_t b_t # {i:A_i=Z_t}.
For a tight anchor-clean word this equals
    H'=Σ_i d_i+Σ_p α_p+Σ_t b_t,
where d_i=V(A_i,B_i).

**Merge two anchors in the same palette.** Choose distinct i,j within
one palette, and give both synchronized anchor pairs the same label i
(instead of j). All other anchors keep their own label; label j is now
unused. Exactly one active anchor--anchor test fails (the oriented cell
between i and j). First give all extras the spare j. Every blocker can
choose an unaffected tag, different from i,j. For any extra p, change only
it to some unaffected own-palette label h (such an h exists). Leave the
other two extras on j. Since both merged anchors were in the same palette,
at least one of these two other extra palettes has no merged anchor;
choose each blocker’s tag from that palette in both words. These tags
are unaffected, distinct from h and from j. Both words remain tight,
and only the pth anchor-match count changes from zero to one. Thus α_p=0
for all p.

**Merge two tags of any one blocker.** For any t, merge two of its anchor
labels i,j, assign the extras the spare j, and let every other blocker choose
an unaffected tag. Each triple has at least one unaffected tag. The blocker
Z_t itself may choose merged label i (both colliding anchors are permitted
tags) or its third unaffected tag. Both words tight, the anchor match
count of Z_t changes from two to one; hence b_t=0.

The residual only has anchor-block entries. Its constant on tight words
equals Σ d_i. Merging any pair i,j as above, with all extras spare and all
blockers choosing unaffected tags, gives V(A_i,B_j)+V(A_j,B_i)=0.

**Split an anchor.** For an oriented edge i→j, leave all anchor labels
identity except B_i=j. The sole failed comparison is (A_i,B_i), because
(A_j,B_i) is untested. Alice anchors remain distinct; Bob anchor labels
omit i. Give all extras spare i; each blocker chooses an unaffected tag
different from i. All other tests pass. Comparing residual score with
Σ d_i gives V(A_j,B_i)=d_i. Alternatively leave all identity except
A_j=i, give all blockers the now-unused Alice anchor label j, and give
extras unaffected own-palette labels different from j. Only (A_j,B_j)
fails; the same untested cell equals d_j. Thus d_i=d_j for every pair,
hence all d_i=d. Opposite untested cells have coefficient d, active
negative anchor cells coefficient −d, diagonal d.

Take a vertex i with an incoming j→i and outgoing i→l, so j≠l≠i.
Set A_i=j and B_i=l, leaving every other anchor identity. On both sides
label i is unused. Give extras unaffected own-palette tags avoiding i,l
(and optionally j); each palette has four elements, so this is possible.
Give all blockers label i. The extra--anchor comparisons pass because
the extras' chosen tags are unaffected own labels, the blocker--anchor
comparisons pass because Alice anchor labels omit i, and extra--blocker
comparisons pass because extras avoid i. The only failed comparison is
(A_i,B_i). Exactly two untested offdiagonal anchor equalities are gained,
(A_i,B_j) and (A_l,B_i), while one diagonal is lost. The residual
constant therefore changes by −d+2d=d; hence d=0.

So V=0 everywhere and U=−ΓW. Every functional constant on the tight
deterministic words is a multiple of W. The projected local body has full
dimension m_A m_B for k≥2 (two-label flip rows/columns isolate each
coordinate). The normal-space dimension of the tight affine hull is
exactly one, proving a facet. The functional has more than one active
coordinate, L=k−1<S=k, and is a proper non-coordinate facet.

## Scope and prior work

Faleiro, Hirsch, Zambrini Cruzeiro and Gisin, arXiv:2603.17030v2 after
Eq.(8) (DOI 10.1103/wccm-zgnl) conjecture L<Q<NS=S for every nontrivial
projected equality facet. Their Appendix G.1 already proves NS=S.
This construction refutes the strict upper clause and makes the companion
two-excess obstruction sharp for projected facets when k≥12; it does not
resolve the strict lower clause. The ordinary Bell polytope facet status
is not asserted here. The construction uses familiar mutually unbiased
bases and state exclusion. We make no novelty claim for those ingredients.
An explicit prior-art check and strict formal proof follow before any
publication decision.
