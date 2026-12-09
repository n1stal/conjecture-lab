# Kim–Monterde–Ahmadi–Chan–Kirkland–Plosker (2024), Remark 8.7(c): complete classification of adjacency PST in line graphs of nontrivial Cartesian products

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.


## Original exact question

Sooyeong Kim, Hermie Monterde, Bahman Ahmadi, Ada Chan, Stephen Kirkland, Sarah Plosker, *A generalization of quantum pair state transfer*, arXiv:2404.16654v1 (April 25 2024), v2 (July 29 2024), Quantum Information Processing 23 (2024), 369, DOI 10.1007/s11128-024-04574-9. Public primary https://arxiv.org/html/2404.16654v2 §8 lines 907–923 states that both factors X1, X2 are connected graphs on n1,n2≥2 vertices. All graphs simple, unweighted here; R denotes ordinary 0/1 incidence. The section studies vertex PST relative to the adjacency matrix of the line graph. Remark 8.7(c) lines 1136–1139 asks whether C4 is the only graph in that class satisfying both perfect plus state transfer between antipodal edges and vertex PST in its line graph. Its concluding sentence explicitly asks for another example satisfying the conditions in Theorem 8.6 or a proof of C4 uniqueness. We prove C4 is the only such graph even without the plus-transfer premise.

Important textual issue: arXiv v2 Theorem 8.6(iii), lines 1115–1116, literally asserts Ψ\{-2}⊂4ℤ for the entire line-graph vertex eigenvalue support. This is inconsistent with its own formula (21) lines 1039 and 1119, which puts both λ−2 and λ in that support for every supported Q-factor eigenvalue λ>0, including C4 with support {−2,0,2}. The intended phase condition on the negative support is instead λ−2∈4ℤ, or λ∈2+4ℤ on the signless factor support. We derive exact phases directly and never assume the misprinted statement. Published landing page https://link.springer.com/article/10.1007/s11128-024-04574-9 ; full version of record inaccessible, so do not assert final published text retains typo. Original physical uniqueness question is answered, not merely the inconsistent literal condition.

Singleton factors are excluded expressly by the source. Without this assumption the theorem is false (e.g. P3□K1=P3 and its line graph K2 has PST). Trivial one-vertex factors are thus not hidden or silently omitted.

## Theorem

Let X,Y be finite connected simple undirected graphs with at least two vertices each. The line graph H=L(X□Y) admits adjacency perfect state transfer between two distinct vertices if and only if X≅Y≅K2. In this case X□Y=C4, H=C4, and the transfer pairs are opposite edges of X□Y (opposite vertices in H). At time π/2 the original product also has signless-Laplacian perfect plus transfer between those edge endpoint states. This is stronger than Remark 8.7(c).

### 1. Actual line graph and general PST spectral consequence

Let G=X□Y, with vertices (a,c) and edges either horizontal (p,y), where p={a,b}∈E(X), y∈V(Y), or vertical (x,q), x∈V(X), q={c,d}∈E(Y). The line graph H has actual edge set of G as its vertex set, and distinct edges adjacent exactly when sharing an endpoint. Use R for the real 0/1 vertex-edge incidence of G, R_X,R_Y similarly. Each incidence column has exactly two ones, hence
A_H=R^T R−2I,
Q_G=RR^T=Q_X⊗I+I⊗Q_Y,
Q_X=R_XR_X^T=D_X+A_X, Q_Y similarly.
The product identity follows entrywise from degrees and the two edge directions. Every signless Q is positive semidefinite since quadratic form Σ_{uv∈E}(f_u+f_v)^2. The −2 eigenspace of A_H is exactly ker R: R^TR z=0 iff ||Rz||²=0. It may be nonzero even though G connected.

Write h_e for the edge coordinate vector. If e≠f and exp(−itA_H) h_e=η h_f for |η|=1, then for each REAL eigenvector z of eigenvalue θ,
e^(−itθ) z_e = η z_f.
Consequently when either coordinate is nonzero both are, and z_f/z_e is a real unit scalar ±1, fixed across all eigenvectors for this θ. This follows just by projecting the equation against z. No simple-spectrum assumption.

For every p={a,b}∈E(X), q={c,d}∈E(Y), the four actual distinct product edges form a square. Define z_{p,q} on the edges of G to be +1 at its two horizontal edges (p,c),(p,d), −1 at its two vertical edges (a,q),(b,q), 0 elsewhere. At each of the four vertices exactly one of each sign is incident, so Rz_{p,q}=0. Every edge occurs in at least one square because both factors connected with ≥2 vertices. Thus at θ=−2 we get nonzero support and e and f must occur in precisely the SAME squares: otherwise a square vector has z_e≠0 but z_f=0 or conversely. In fact their signs at −2 are + for parallel directions and − for crossed directions.

### 2. Exhaust all square-incidence possibilities; eliminate crossed edges

If e=(p,y), f=(p',y') are both horizontal, their square sets are {(p,q):q incident y} and {(p',q):q incident y'}. These sets nonempty and equal imply p=p', with y≠y' because e≠f. Every edge incident to y is then incident also to y'; because Y simple, its sole possible such edge is {y,y'}, which must occur. Thus both have degree one and, as Y connected, Y=K2. Both vertical reduces by interchanging factors.

If e=(p,y), f=(x,q) are crossed, their square sets are {(p,q'):q' incident y} and {(p',q):p' incident x}. Equality gives p incident x, q incident y, and no other edge incident at x or y in their respective factors. So x and y are pendant, p={x,x'}, q={y,y'}.

For arbitrary real Q_X eigenvector u of eigenvalue λ and Q_Y eigenvector w of eigenvalue μ, with λ+μ>0, the nonzero vector
z=R^T(u⊗w)
is an A_H eigenvector of eigenvalue λ+μ−2 (by Q_G formula, ||z||²=(λ+μ)||u⊗w||²>0 if u,w nonzero). Its entries at crossed e,f are
z_e=(u_x+u_{x'})w_y=λ u_x w_y,
z_f=u_x(w_y+w_{y'})=μ u_x w_y,
using x,y pendant and the Q row equations. Fix a Perron eigenvector w of the nonnegative irreducible Q_Y, so μ>0 and w_y≠0. Or avoid Perron: μ>0 with some w_y≠0 must exist because e_y^T Q_Y e_y=1>0 and Q_Y PSD. For EVERY λ in the eigenvalue support of e_x under Q_X choose u with u_x≠0. Since λ≥0, μ>0, z_f≠0 and λ+μ>0. PST requires |z_e|=|z_f|, so λ=μ. But e_x has at least two distinct eigenvalues in its support, because Q_X e_x=e_x+e_{x'} is not collinear with e_x. Contradiction. No crossed case.

### 3. Parallel case forces a positive support eigenvalue strictly below 2 unless X=K2

We now have G=X□K2, two candidate horizontal edges h0,h1 corresponding to the same edge p={a,b} of X, in layers 0,1. Let v=e_a+e_b in vertex space of X. Every square vector containing h0 contains h1 with same + sign; at least one such square exists. Thus the PST equation at θ=−2 forces η=e^(+2it), and for EVERY eigenvector z∈ker R, z_h0=z_h1. Therefore h0−h1 ∈ (ker R)^⊥ = im R^T by finite-dimensional real linear algebra.

Choose f=(f0,f1) in the vertex space of G with R^T f=h0−h1. Its coordinates on every vertical edge are zero, so f0+f1=0. Its horizontal coordinates in layer 0 say R_X^T f0 = δ_p (the edge basis vector). In particular f0(a)+f0(b)=1 and f0(u)+f0(w)=0 for ALL edges {u,w}≠p of X. Set B=Q_{X−p}, where deleting p retains every vertex and may disconnect the graph. Then B≥0, Bf0=0, and <v,f0>=1. Hence if P is the orthogonal projection onto ker B, Pv≠0. Also Q_X=B+vv^T exactly, because incidence outer products sum edgewise.

Let K be the real cyclic subspace span{B^j v:j≥0} in the finite vertex space. Since B symmetric, K is B-invariant. Its distinct eigenvalues are precisely the support of v; the orthogonal projection of v on each distinct eigenvalue spans that eigenspace of B|K. This follows by Lagrange interpolation polynomials in B for its finite spectrum. In particular ker(B|K)=ℝ Pv, one-dimensional; and Pv∈K. K is Q_X-invariant since rank-one vv^T maps every vector to scalar v. Conversely the cyclic space of v under Q_X is contained in K, and is B-invariant since B=Q_X−vv^T. Hence these two cyclic spaces coincide. On K, Q_X is positive definite: if x∈K and x^T Q_X x=0, then Bx=0 by PSD and <v,x>=0, so x is a multiple of Pv perpendicular to v and therefore x=0. Because v is cyclic for Q_X on K, each eigenvalue of Q_X|K lies in v's support.

The unit vector w=Pv/||Pv||∈K has B w=0 and
w^T Q_X w = |<v,w>|² = ||Pv||² ≤ ||v||² = 2.
Equality iff Pv=v, i.e. v∈ker B. But v∈ker B means Σ_{edges {u,w}≠p}(v_u+v_w)^2=0, so no edge other than p is incident to a or b (the entries of v are 1 at a,b and 0 elsewhere, nonnegative). Since X is connected, this forces X=K2. Thus if X≠K2, min eigenvalue λ of Q_X|K satisfies 0<λ≤||Pv||²<2, by the Rayleigh variational principle. In particular λ is an actual eigenvalue of Q_X and in the support of v; choose real eigenvector u with <v,u>≠0.

### 4. Exact phase contradiction in the parallel case

For K2, Q_{K2}=[[1,1],[1,1]]. Real eigenvectors w_+=(1,1) eigenvalue 2 and w_-=(1,−1) eigenvalue 0. The lifted line eigenvectors z_±=R^T(u⊗w_±) are nonzero because λ>0. Their A_H eigenvalues respectively λ (plus) and λ−2 (minus). Their entries at h0 both equal <v,u>≠0; at h1 respectively +<v,u> and −<v,u>. The PST phase identity yields
e^(−itλ)=η,qquad e^(−it(λ−2))=−η,qquad η=e^(+2it).
Taking ratio gives e^(2it)=−1 and hence t=(2j+1)π/2 for some integer j (positive t if desired). The minus equation then gives e^(−itλ)=−1 as well? Carefully substitute the third equation: e^(−itλ)e^(2it)=−e^(2it), so e^(−itλ)=−1 (equivalently the plus equation η=e^(2it)=−1). Thus tλ=(2ℓ+1)π, λ=2(2ℓ+1)/(2j+1) is rational. Since Q_X is an integer matrix, its eigenvalues are algebraic integers (monic characteristic polynomial); a rational algebraic integer is an integer by rational root theorem. The displayed ratio actually implies λ≡2 mod4, because its odd denominator divides 2(2ℓ+1), hence divides the odd numerator factor, leaving an odd integer times 2. Contradiction to 0<λ<2. So X=K2.

Note the use of the −2 square eigenspace is essential; positivity/integrality of λ only applied on the actual support. No assumption of bridge sides bipartite, no dependence on Theorem 8.6 or its possible errata.

### 5. C4 attains and all pairs are classified

If X=Y=K2, then G=C4 and H=L(C4)≅C4. Write S=[[0,1],[1,0]]. The adjacency A_{C4}=S⊗I+I⊗S, with commuting summands and exp(−it S)=cos(t)I−i sin(t)S. At t=π/2, exp(−it A_{C4})=−S⊗S, taking every vertex to its opposite vertex, so PST exists exactly as required. Necessity above excludes crossed edges and same-layer/nonmatching pairs, leaving precisely the opposite edges of G. For the plus transfer on original G, Q_G=2I+A_G, so at π/2 exp(−it Q_G)=exp(−2it) exp(−it A_G)=S⊗S. It carries the sum of the two endpoint basis vectors of any edge to the sum for its opposite edge, with phase +1. Thus both phenomena requested in Remark 8.7(c) occur.

## Bounded novelty preflight

- Exact indexed searches for Kim/Monterde/Remark8.7/C4/line graph/Cartesian products/PST and variants 2025–26, including arXiv and TrureTuring, EvidencePress, Conjectures.io, Yuxuan Zhang, no exact later resolution found. Original §8 expressly asks the question. Related original n-cube line graph Corollary7.7 is only one known subclass; original theorem has printed arithmetic inconsistency noted above.
- Monterde's 2025 thesis https://mspace.lib.umanitoba.ca/server/api/core/bitstreams/5459043e-de2b-4617-b323-694eca552e14/content, 184 PDF pages, text finds "Cartesian products" concern other composite systems; find "the only known graph" no matching line graph uniqueness.  Kirkland–Monterde–Plosker 2026 *Perfect (s,r)-state transfer*, arXiv:2609.10713v1, text find "line graph" none.
- LAIF arXiv:2612.01141v1 full HTML find Monterde no match. TrureTuring public conjectures index finds Monterde or Cartesian products no matching exact item. Prior ordinary Conjectures registry coverage incomplete on this newest phrasing; no claim of absolute priority. 



## Shorter parallel proof
The rank-one cyclic lemma above can be entirely avoided by a spectral moment equality. From R_X^T f0=δ_p, we already obtain Q_X f0=R_Xδ_p=v and <v,f0>=1, ||v||²=2. Let (u_i) be an actual real orthonormal eigenbasis of Q_X, eigenvalues λ_i≥0, c_i=<u_i,f0>. Then <u_i,v>=λ_i c_i and
  Σ_i λ_i c_i²=1,  Σ_i λ_i² c_i²=2.
For any i with λ_i>0 and c_i≠0, <u_i,v>≠0, so the exact parallel PST phases from section 4 applied to this u_i give λ_i rational integer and ≡2 mod4. In particular λ_i≥2. Therefore every real term λ_i(λ_i−2)c_i² is nonnegative, including zero-eigenvalue and zero-coefficient cases. Their sum is 2−2·1=0, so each vanishes. Consequently λ_i(λ_i−2)c_i=0 for all i, and Q_Xv−2v=Σ_i λ_i(λ_i−2)c_i u_i=0. At a, (Q_Xv)_a=d(a)+1=2; at b similarly. Both endpoints have degree one; as X is connected, X=K2. This is the same exact contradiction and avoids invariant subspace/Rayleigh APIs in Lean. It follows directly from the same spectral proof ingredients and does not require new existence assumptions.
