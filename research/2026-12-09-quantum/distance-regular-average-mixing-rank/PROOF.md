# Complete average-mixing rank theorem for distance-regular graphs

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## Original problem and precise endpoint
Gabriel Coutinho and Krystal Guo, *Selected open problems in continuous-time quantum walks*, DOI 10.1515/spma-2024-0025, §4 published Open Problem 4.2, https://www.degruyterbrill.com/document/doi/10.1515/spma-2024-0025/html lines 429–433. Preprint arXiv:2404.02236v1 (https://arxiv.org/html/2404.02236v1 lines 293–306) calls the identical question Open Problem 4.1. It asks for full rank of ordinary Cesàro quantum average mixing for primitive distance-regular graphs. The journal's preceding paragraph explicitly says complete graphs on more than two vertices have full rank, indicating intended avoidance of the K2 degeneracy. The statement itself omits an order restriction.

**Theorem (stronger than the requested result).** Let G be any finite connected distance-regular simple graph on n vertices, diameter D≥1, and let A_D be its distance-D adjacency matrix (valency k_D>0). Its ordinary adjacency continuous-time Cesàro average mixing matrix Mhat satisfies
  ker Mhat = ker(A_D + k_D I).
Hence rank(Mhat) = n minus the number of bipartite connected components of the distance-D graph. In particular every primitive distance-regular graph on n≥3 vertices has full rank. The one-vertex graph also has full rank. If the term primitive includes K2 by the convention that every nontrivial distance relation is connected, the literal printed universal assertion has exactly the K2 degenerate exception (rank 1<2); the intended nondegenerate theorem holds for all other orders. This is a full unrestricted mathematical result, not a subclass or computation.

## 1. Radial eigenbasis and the self-square criterion
Write A=A_1 for adjacency, k=k_1, and θ_0=k>θ_1>…>θ_D for distinct adjacency eigenvalues; E_i are real symmetric spectral idempotents and m_i=rank E_i. Since G is distance-regular, A_l (0≤l≤D) are polynomials in A, span its adjacency algebra, and E_i=(m_i/n) sum_l u_l(i) A_l, where u_0(i)=1 and u_l(i)=P_{il}/k_l are the cosine sequence. Here k_l is the size of every distance-l sphere; k_0=1. A_l E_i=k_l u_l(i)E_i. Set g_i(l)=u_l(i). The radial weighted inner product on R^{D+1} is ⟨v,w⟩_0=sum_{l=0}^D k_l v_l w_l. Because tr(E_i E_r)=delta_{ir} m_i, and counting n k_l ordered pairs at distance l gives tr(E_i E_r)=(m_i m_r/n) sum_l k_l g_i(l)g_r(l), the vectors h_i=sqrt(m_i/n) g_i form an orthonormal basis. Completeness gives sum_i h_i(l)^2=1/k_l for each l (evaluate the row norm of the square orthogonal matrix with entries sqrt(k_l) h_i(l)).

The continuous-time walk U(t)=exp(it A)=sum_i exp(it theta_i)E_i. The Cesàro limit Mhat=sum_i E_i∘E_i follows termwise because distinct theta_i−theta_r≠0 oscillations have mean tending to zero, while i=r terms remain. Each E_i∘E_i is PSD by the Schur product theorem, and belongs to the adjacency algebra because the E_i are combinations of distance matrices with disjoint support. Thus each E_i∘E_i acts by a scalar L_{ij}≥0 on the range of E_j, and Mhat acts there by sum_i L_{ij}≥0.

Fix j, write f=g_j, and I_i=⟨f,g_i²⟩_0 (pointwise square). Direct trace:
  L_{ij} = (1/m_j)tr(E_j(E_i∘E_i))
         = (m_i²/n²) sum_l k_l f_l g_i(l)^2
         = (m_i²/n²) I_i.
The ordered-pair factors are n k_l, E_j entry (m_j/n)f_l, and squared E_i entry (m_i/n)^2 g_i(l)^2. Therefore I_i≥0 for every i. Define R_i=(m_i/n) I_i=⟨f,h_i²⟩_0≥0. Completeness gives
  sum_i R_i = sum_{l=0}^D f_l.
Consequently Mhat vanishes on E_j iff every I_i=0 iff every R_i=0 iff sum_l f_l=0. No assumption on sign of individual cosines or rationality.

## 2. Discrete radial Laplacian and Dirichlet trace
Let b_l,c_l,a_l be intersection numbers, b_D=c_0=0, a_l+b_l+c_l=k, b_l>0 for l<D, c_l>0 for l>0. Define radial Laplacian Δ by
  (Δv)_l=b_l(v_l−v_{l+1})+c_l(v_l−v_{l−1}),
omitting missing endpoints. This is kI minus adjacency restricted to radial functions. The cosine recurrence gives Δg_i=beta_i g_i, beta_i=k−theta_i (beta_0=0, beta_i>0 for i>0). Put w_l=k_{l−1} b_{l−1}=k_l c_l>0 for edge indices l=1,…,D, by counting interlayer edges. Define gradient (∇v)_l=v_{l−1}−v_l and edge inner product explicitly ⟨z,z'⟩_1=sum_{l=1}^D w_l z_l z'_l. Summation by parts gives
  ⟨v,Δv'⟩_0=⟨∇v,∇v'⟩_1.
Indeed each layer edge contributes w_l[v_{l−1}(v'_{l−1}−v'_l)+v_l(v'_l−v'_{l−1})]=w_l∇v_l∇v'_l. So Δ is self-adjoint. For i=1,…,D, the vectors eta_i=(∇h_i)/sqrt(beta_i) form an orthonormal basis of R^D with edge inner product, since ⟨∇h_i,∇h_r⟩_1=beta_r δ_ir and there are exactly D positive beta values. Hence sum_{i=1}^D eta_i(l)^2=1/w_l at each edge.

For any radial v, elementary expansion of the squared differences gives the exact product identity at l:
  Δ(v²)_l=2v_l(Δv)_l−b_l(v_l−v_{l+1})²−c_l(v_l−v_{l−1})².
Apply to v=h_i, multiply by k_l f_l and sum over l. Since Δf=alpha f (alpha=beta_j), Δh_i=beta_i h_i, and Δ self-adjoint, the left is alpha R_i. The two negative sums combine, counting each radial interlayer edge from both endpoints, to give
  sum_{l=1}^D w_l (f_{l−1}+f_l) (∇h_i(l))² = (2 beta_i−alpha) R_i.  (★)
This identity is exact, including endpoints and factors; no regularity beyond distance regularity.

If Mhat vanishes on E_j, each R_i=0 by §1, so the sum in (★) is zero for all i. Divide by beta_i for i>0 and sum using edge basis completeness:
  0 = sum_{l=1}^D (f_{l−1}+f_l)
    = 2 sum_{l=0}^D f_l − f_0 − f_D
    = −1−f_D.
Thus f_D=−1. This is the key new endpoint argument; it uses both vertex and gradient orthonormal-basis traces, not any classification of distance-regular graphs.

## 3. Converse and full kernel characterization
Assume f_D=u_D(j)=−1. Fix x,y with d(x,y)=D (there is such a pair by definition). The columns E_j e_x, E_j e_y both have squared norm m_j/n since E_j is a projection with constant diagonal. Their inner product is E_j(x,y)=−m_j/n. Hence E_j e_y=−E_j e_x by squared norm of their sum. On a shortest x-to-y geodesic, for each l choose z with d(x,z)=l and d(y,z)=D−l. Then E_j(y,z)=−E_j(x,z) gives f_{D−l}=−f_l, since m_j/n>0. Pairing all l yields sum_l f_l=0; by §1 this implies Mhat vanishes on range E_j. Conversely §2 already proves it vanishes only when f_D=−1. The distance-D matrix acts there by k_D f_D, so the two complete orthogonal spectral decompositions have precisely the same zero blocks. This proves ker Mhat=ker(A_D+k_D I).

Since the distance-D graph is k_D-regular and simple for D≥1, its signless Laplacian Q_D=A_D+k_D I has quadratic form sum_{unordered edges xy}(v_x+v_y)^2. Null vectors are exactly assignments with v_x=−v_y along each edge. A connected bipartite component gives one-dimensional nullspace (assign constant opposite signs on each part); a nonbipartite component contains an odd cycle forcing zero on that component. Because k_D>0, there are no isolated vertices, although the statement also works for isolated vertices with their own valency. Thus rank(Mhat)=n−b, b the number of bipartite components of the distance-D graph.

## 4. Primitive exact scope and all small-order conventions
Use standard metric association-scheme primitivity: every nontrivial distance relation graph is connected (Smith’s standard characterization for valency≥3 is imprimitive iff bipartite or antipodal; we do not invoke it, in particular odd composite cycles need the connected-relations definition). If n≥3 and all distance relations connected, suppose distance-D graph bipartite. Its −k_D eigenspace is unique 1D by the previous argument and has sign vector s with entries ±1. The adjacency algebra decomposition of A_D includes the E_j, hence exactly one E_j has f_D=−1 and rank1; E_j=ss^T/n. By pigeonhole, two distinct vertices x,y have equal signs. Their distance r≥1 gives E_j(x,y)=1/n, hence u_r(j)=1. But A_r acts on s by k_r u_r(j)=k_r, and connected k_r-regular relation graph has only constant vectors in that eigenspace (from the usual unsigned Laplacian energy or PF). This contradicts s having both signs, as distance-D graph has an edge. So distance-D graph cannot be bipartite. Rank(Mhat)=n follows. No need to invoke classification or exclude D=1. For n=1, A=[0], U(t)=[1], average matrix [1], rank1. If K2 is allowed as primitive under the connected-relations convention, A_D=A_1 swap, distance graph bipartite connected, rank1; directly E0=J/2, E1=(I−A)/2, squared sum=J/2. Some authors only discuss primitive DRGs with k≥2 or use nonbipartite convention even for k=1; either way the intended problem n>2 is fully answered. Published context explicitly says complete graphs (on more than two vertices); the rigorous result states the precise degenerate exception rather than exploiting it.

## 5. Optional stronger quantitative matrix identity
The proof actually establishes for any j>0 (alpha>0), using (★), normalized edge basis, and R_0=⟨g_j,h_0²⟩_0=0 by orthogonality to constants,
  sum_l (f_{l−1}+f_l) = sum_{i>0}(2−alpha/beta_i) R_i,
  f_0+f_D=2 sum_i R_i−sum_l(f_{l−1}+f_l)
          =alpha sum_{i>0} R_i/beta_i.
For j=0 the same calculation yields f_0+f_D=2R_0=2; R_0=1. Substituting R_i=(n/m_i)L_{ij} gives the exact ordinary matrix identity (all factors commute):
  I + A_D/k_D − 2E_0
    = n (kI−A) sum_{i=1}^D (E_i∘E_i)/(m_i (k−theta_i)).
This identity also gives the full kernel theorem because on the nonconstant spectral subspace, kI−A is strictly positive, and the positive combination of self-Schur squares has the same kernel as their sum there (E_0∘E_0 affects constants only). It is optional, not needed by the elementary proof.


## Primitivity convention
For the usual connected-distance-relations convention, see van Dam–Koolen–Tanaka (2016), [Distance-regular graphs](https://arxiv.org/abs/1410.6294), and Bailey (2015), [On the metric dimension of imprimitive distance-regular graphs](https://www.math.mun.ca/rbailey00/papers/imprimitive.pdf). The proof does not invoke a classification by bipartiteness or antipodality.
