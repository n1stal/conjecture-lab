# The average mixing matrix of a tree has unbounded rank with its order

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.
## Complete proof of Godsil–Guo–Sinkovic (2018), Conjecture 7.1


## Exact original scope

Chris Godsil, Krystal Guo and John Sinkovic, *Average mixing matrix of trees*, Electronic Journal of Linear Algebra 34 (2018), 269–282. Published primary PDF https://journals.uwyo.edu/index.php/ela/article/download/1877/1877/1877 printed p282, §7 Conjecture 7.1, PDF p13 lines1123–1125: for every k, only finitely many trees T have average mixing matrix of rank at most k. This is unrestricted (all finite trees), not only simple-spectrum trees: their introductory theorem has the simple-spectrum hypothesis, but the final Table3 and conjecture explicitly refer to all trees. Earlier arXiv:1709.07907v1 https://arxiv.org/pdf/1709.07907 §7 p14 lines963–967 asks for a nonconstant increasing lower bound as a function of order for every tree. Our explicit bound gives a lower bound tending to infinity and resolves both exact versions.

For an ordinary finite simple graph with real symmetric adjacency A, the actual average mixing matrix is
  Mhat = lim_{T→∞} (1/T) ∫_0^T [|exp(itA)_{uv}|²]_{uv} dt.
The original Theorem2.1, or direct spectral averaging, gives Mhat=Σ_θ E_θ∘E_θ, with E_θ the real orthogonal spectral projector. Indeed exp(itA)=Σ_θ exp(itθ)E_θ, and the average of exp(it(θ−ψ)) is 0 when θ≠ψ and 1 otherwise. We use exactly this matrix.

## Main theorem

Let T be any finite tree on n≥1 vertices, with average mixing matrix Mhat of rank k. Then
  **n ≤ k·(1+2·3^{binom(k+4,3)}).**
In particular for each fixed integer k≥0 the number of trees with rank at most k is finite up to isomorphism. The proof even applies to every finite forest, though only the tree statement is needed. No bound on degrees, diameter or eigenvalue multiplicity is assumed, and no simple-spectrum hypothesis occurs. The displayed bound is intentionally coarse, not a claimed sharp order relation.

### 1. A k-dimensional space of all coordinatewise eigenvector squares

Write A=Σ_θ θ E_θ. For a real eigenspace of eigenvalue θ and real orthonormal basis v_1,...,v_m, let v_i∘v_j denote coordinatewise multiplication. Then
  E_θ∘E_θ = Σ_{i,j=1}^m (v_i∘v_j)(v_i∘v_j)^T.
This follows entrywise by expanding E_θ(u,v)^2. Hence Mhat is a sum of real rank-one positive semidefinite matrices. Its column space S over R is precisely the span of the vectors v_i∘v_j over all eigenspaces; equivalently the span of f∘f for all real eigenvectors f of A. The equivalence follows by polarization within one eigenspace:
  2 v_i∘v_j = (v_i+v_j)∘(v_i+v_j)−v_i∘v_i−v_j∘v_j.
For any matrix X, image(XX^T)=image(X) (the kernels of XX^T and X^T coincide by positivity), so dim_R S=k. In particular every real eigenvector square lies in S.

Every eigenvalue multiplicity, including that of 0, is at most k. To see this independently of diagonal entries, fix θ with multiplicity m. Make the n×m real orthonormal-column matrix V whose columns are v_1,...,v_m; write r_u∈R^m for its row at u. The n×m² matrix W with rows r_u⊗r_u has WW^T=E_θ∘E_θ. Choose m independent rows r_{u_1},...,r_{u_m} of V. The tensors r_{u_i}⊗r_{u_i} are independent: apply dual linear functional ℓ_j⊗ℓ_j, where ℓ_j(r_{u_i})=δ_{ij}, to any linear relation, isolating its jth coefficient. Thus rank(E_θ∘E_θ)=rank(W)≥m. Since all summands of Mhat are PSD, their images are subspaces of S, so k≥m. This argument is valid for repeated eigenvalues and zero.

### 2. Turn all nonzero eigenvalues into solutions of bounded-variable cubic equations

Let B be the unsigned vertex-edge incidence matrix of T: B_{v,e}=1 if v is an endpoint of e, 0 otherwise. Because T is a tree, B's columns are linearly independent. A direct proof: if Bz=0, at any leaf the sole incident edge coefficient is 0. Delete that leaf and edge and repeat; all coefficients vanish. The same works for a forest componentwise, over R or C. For n=1 (no edges) this is vacuous injection. Thus B has a well-defined inverse L:im(B)→R^{E(T)} on its image, extended complex-linearly when needed. Denote its coordinate functionals L_e.

If f is a nonzero real eigenvector with eigenvalue θ≠0, set p=f∘f∈S, and for each edge e={u,v} set z_e=f_u f_v. Multiplying the eigenvector equation at v by f_v gives exactly
  θ p = Bz.
Hence p∈S0:=S∩im(B), and z=θ L(p), where uniqueness uses the acyclic incidence injection. Squaring every edge equation yields
  **λ L_e(p)^2 = p_u p_v for all e={u,v}, with λ=θ².**       (∗)
Here p≠0 and λ≠0. Write d=dim_R S0≤k, choose any real basis and identify its complexification with C^d. Regard each p_v and L_e(p) as a homogeneous linear polynomial in the d complex coordinates. Equations (∗) are polynomials of total degree at most 3 in d+1 variables (p coordinates, λ), with real coefficients but considered over C. Thus every squared nonzero eigenvalue of the actual graph appears as a λ-coordinate of a complex solution with p≠0, λ≠0.

### 3. Crucial converse for arbitrary complex solutions, including zeros in every pattern

This is more than a necessary spectral condition. Fix ANY complex solution of (∗), with λ≠0 and p≠0 in S0⊗C. Choose a complex square root θ of λ (θ≠0). Consider the induced subgraph on supp(p)={v:p_v≠0}. It is a nonempty forest. Fix one connected component C of this induced forest.

For any edge e touching a zero coordinate, its right side in (∗) is 0; since λ≠0, L_e(p)=0. On an edge e={u,v} within C, both p_u,p_v are nonzero, so θ L_e(p)≠0. Choose any vertex r of C and any square root f_r of p_r (nonzero). Orient its tree edges away from r. Along each edge from u to a new child v, define
  f_v = θ L_e(p)/f_u.
Because of (∗), f_v²=p_v and f_v≠0. This assigns f_v consistently to all vertices of C: the unique simple path from r in a tree makes conflicting cyclic conditions impossible. Thus f_u f_v=θ L_e(p) on every edge of C, with f_v²=p_v.

For v∈C, the equality B L(p)=p holds by construction, and all incident edges to zero-coordinate vertices have zero L_e. Every incident edge to a nonzero vertex stays within the same component C. Therefore
  θ f_v² = θ p_v = θ Σ_{e∋v} L_e(p)
          = Σ_{u adjacent to v within C} f_u f_v.
Divide by f_v≠0. This is the exact adjacency eigenvector equation A(C) f=θ f on the induced tree C. Thus θ is an eigenvalue of one of the finitely many induced subtrees of this fixed finite tree T; since A(C) is real symmetric it is real, although complex reconstruction was permitted. In particular the set of all possible λ≠0 under all complex solutions of (∗) with p≠0 is finite. This conclusion is valid even when some original coordinates vanish: we never need to impose the original eigenvector equation at vertices outside C. If C were an isolated vertex, it would imply θ=0, contradicting λ≠0, so such an invalid case cannot occur. No positivity, square-root branch continuity, or global eigenvector reconstruction across different support components is assumed.

### 4. Uniform algebraic component bound depending only k

Let X⊂C^{d+1} be the affine zero set of all polynomial equations (∗) and let U=X∩{p≠0, λ≠0}, a Zariski-open subset of X (p=0 means all d basis coordinates zero). The λ-image of U is finite by Section3. Every irreducible component Y of X meeting U has irreducible nonempty open subset Y∩U. If the finite λ-image is {c1,...,cs}, then
  Y∩U = ⋃_{i=1}^s [Y∩U∩{λ=ci}],
a finite union of closed subsets in Y∩U. Irducibility forces one of them to equal Y∩U. Thus λ is constant on each component meeting U. It follows that the number of distinct λ-values in U is at most the number of irreducible components of X. Components entirely contained in p=0 or λ=0 do not count; in particular the obvious spurious family (p=0, arbitrary λ) causes no problem.

For clarity, the needed component count has a standard explicit degree bound even though there are n−1 original equations. The vector space of polynomials of total degree ≤3 in d+1 variables has dimension R=binom(d+4,3). Choose a basis of the linear span of the defining polynomials, consisting of at most R of those polynomials. Their common zero set is exactly X, since all original polynomials are linear combinations. Hence X is cut out by at most R hypersurfaces of degree ≤3.

Use the usual degree of an irreducible affine variety (degree of its projective closure), and for a reducible variety sum the degrees of all its irreducible components, regardless of their dimensions. The affine Bézout inequality says that intersecting by a hypersurface of degree D multiplies this total degree by at most D. One can apply the classical projective hypersurface Bézout theorem componentwise: components contained in the hypersurface retain their degree; components not contained have total degree of their affine intersections at most D times the old degree (projective closure can only introduce additional components at infinity). A zero-dimensional component not contained contributes nothing. Removing duplicates or contained components can only decrease this sum. This also covers empty intersections and equations of degree zero (omit identically zero polynomials; a nonzero constant gives empty X). For a standard reference for this affine form, see Joos Heintz, *Definability and fast quantifier elimination in algebraically closed fields*, Theoretical Computer Science 24 (1983), 239–277, DOI https://doi.org/10.1016/0304-3975(83)90002-6, affine Bézout inequality. Starting with C^{d+1} of degree1 and intersecting by the ≤R degree≤3 equations gives total degree(X)≤3^R. Each irreducible component has positive integer degree, so
  #irreducible components of X ≤3^R≤3^{binom(k+4,3)}.
Consequently every fixed tree of average mixing rank k has at most this many distinct squared nonzero eigenvalues. This bound is independent of its number of vertices.

### 5. Conclude the original finite-tree conjecture

Squaring is at most two-to-one among nonzero eigenvalues, so the number of distinct eigenvalues of A is at most 1+2·3^{binom(k+4,3)}, the extra 1 allowing eigenvalue 0. Section1 bounds every eigenspace multiplicity by k. Summing multiplicities proves
  n ≤ k·(1+2·3^{binom(k+4,3)}).
For the one-vertex tree, A=0 and Mhat=[1] so k=1; the result holds. If a tree has rank 0 it is impossible for n≥1 (see Mhat PSD with nonzero summands, or doubly stochastic). If d=0, Section2 shows A has no nonzero eigenvalues, so A=0, and connectedness forces n=1. Thus no omitted degenerate case. For fixed rank bound K, substitute k≤K and monotonicity of the displayed bound to bound n. Only finitely many simple graphs, hence trees up to isomorphism, have bounded order. This is the literal entire Conjecture7.1, and inversion of this unbounded order bound gives the earlier preprint's increasing lower-bound question.

The theorem does not extend in this form to arbitrary graphs: cycles allow inconsistency in the reconstruction of f from edge products, and unsigned incidence may be noninjective. This explains why the team's separate rank-two infinite family for general graphs (Coutinho–Guo2024 OP4.1) is not in conflict. In fact forests have the same acyclic incidence and reconstruction, so the argument proves bounded order for any finite forest of fixed average mixing rank.

## Novelty and source screen

Published Conjecture7.1 exact final line and earlier arXiv exact question checked directly. Original lower bound Theorem5.7 is only a constant for simple-spectrum trees, while the data Table3 motivates growth. Search exact title, author names, “Conjecture 7.1”, “number of trees” and fixed-rank finite average mixing through 9 December 2026 returned original paper, Kimmerling's 2021 tree/star and later windmill studies, and related 2024 general-graph open questions, but no matching unrestricted theorem. 2026 arXiv:2610.27498 proves complete-graph trace optimality and other local bounds, distinct; path “uniform average mixing” over a freely chosen time distribution is not the Cesàro AM rank here. Targeted Conjectures.io, TrureTuring, LTS and LAIF arXiv:2612.01141 searches found complete-graph trace conjecture and discriminant-denominator results, not this tree theorem. Priority screen provisional, cannot guarantee no unindexed prior. Most important mathematical novelty is the acyclic inverse edge-flow square equations and their arbitrary-complex converse, reducing unbounded tree order to a uniformly bounded-variable algebraic projection.

No numerical computation is required.

## Optional stronger quantitative bounds (same conjecture)

The component-count argument can sharpen to degree(X) ≤3^{d+1} for the number of components (we only need that count). Let m=d+1. Starting with X0=C^m, choose successive linear combinations g_i of the original defining polys with degree≤3 as follows. At each step, among irreducible components Y of X_{i−1} not contained in X, at least one original polynomial is not identically zero on Y. Thus the coefficient vectors of combinations vanishing identically on Y form a proper linear subspace. Choose coefficients outside the finite union of those proper subspaces, possible over C. Put X_i=X_{i−1}∩Z(g_i). Every component not contained in X after step i has dimension at most m−i, by induction since the parent component not contained in X is cut properly. After m steps, all remaining non-X components are isolated points disjoint from X. Every irreducible component of X must therefore be an irreducible component of X_m: it lies in one component of X_m, which cannot be an extraneous point, and maximality inside X forces equality. The sum of degrees of the components of X_m is ≤3^m by the same affine Bézout inequality. This gives the better bound n≤k(1+2·3^{k+1}).

An even stronger logarithmic-rank bound follows from a standard homogeneous resultant, avoiding irreducible component counting altogether after Section3. If d≥1, choose λ0≠0 outside the finite set of solution λ-values from Section3. At λ0, the homogeneous quadratics
    F_e(p,λ0)=λ0 L_e(p)^2−p_u p_v
have no nonzero common root, equivalently no common zero in P^{d−1}(C). Select d linear combinations q_i(p,λ0) with no common projective zero: start from P^{d−1}, at each step choose a combination not identically zero on any irreducible component of the current common-zero variety. This is possible since the full original common zero set is empty, and a finite union of proper linear subspaces of coefficients cannot exhaust C^{E(T)}. Each proper intersection lowers dimension, so after d combinations the common zero set is empty. Use these same constant coefficients at variable λ, obtaining d homogeneous quadratic forms q_i(p,λ) whose coefficients are affine-linear in λ.

The classical homogeneous multivariate resultant Res(q_1,...,q_d) vanishes precisely when the forms have a common nonzero root over an algebraically closed field. It is a polynomial separately homogeneous in the coefficients of each q_i of degree 2^{d−1} (product of the other d−1 form degrees). Thus the specialization R(λ) is a univariate polynomial of degree at most d·2^{d−1}, nonzero because R(λ0)≠0. Any allowed λ from (∗) yields a common nonzero root of the q_i, so is a root of R. The number of distinct nonzero squared eigenvalues is consequently ≤d·2^{d−1}. Including the possible zero eigenvalue and multiplicities≤k yields the markedly stronger explicit bound
    **n ≤ k·(1+d·2^d) ≤ k·(1+k·2^k).**
The d=0 case is trivial as before. This also proves rank Ω(log n), quantitatively k≥log₂n−2log₂k−O(1), though no sharp asymptotic rate is claimed. The standard resultant theorem is classical Macaulay; see e.g. C. D'Andrea and A. Dickenstein, *Explicit formulas for the multivariate resultant*, J. Pure Appl. Algebra 164 (2001), 59–86, DOI https://doi.org/10.1016/S0022-4049(00)00145-6, arXiv https://arxiv.org/abs/math/0007036; or B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS 97 (2002), chapter on classical multivariate resultants, theorem characterizing vanishing and multidegrees. The original fully proved coarse bound did not require this stronger resultant theorem.
