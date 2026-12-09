# Uniform sphere maximizes fractional random simplex and parallelepiped volumes

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## Exact theorem and original scope

Let d≥2, and let σ be normalized uniform surface measure on S^{d−1} in R^d. For every real 0<s≤2 and Borel probability measure μ on this sphere, the following hold:
- For 3≤k≤d, write V_k(x_1,…,x_k) for the Euclidean k-dimensional volume of the parallelepiped spanned by the k vectors. Then
  ∫ V_k(x_1,…,x_k)^s dμ^{⊗k} ≤ ∫ V_k(x_1,…,x_k)^s dσ^{⊗k}.
- For 3≤k≤d+1, write A_k(x_1,…,x_k) for the Euclidean (k−1)-dimensional volume of the simplex with these k points as vertices. Then
  ∫ A_k(x_1,…,x_k)^s dμ^{⊗k} ≤ ∫ A_k(x_1,…,x_k)^s dσ^{⊗k}.

These are the two conjectural families in Bilyk, Ferizović, Glazyrin, Matzke, Park and Vlasiuk, *Optimal measures for multivariate geometric potentials*, arXiv:2303.14258 (2023), Indiana Univ. Math. J. 74 (2025), DOI 10.1512/IUMJ.2025.74.60289, https://arxiv.org/pdf/2303.14258, introduction p.3 and §2.5 p.8 (PDF lines 648–649). The open range is 0<s<2 for all meaningful k≥3; s=2 is the earlier known endpoint, also obtained here. The simplex conjecture for s>2 is distinct and not addressed. No uniqueness assertion is made: the two requested conclusions concern maximality, not unique maximality. For k outside the geometric ranges, volume is identically zero if interpreted as higher-dimensional Euclidean content. The earlier triangle and origin-tetrahedron s=1 questions in *Potential theory with multivariate kernels*, arXiv:2104.03410 (2021), §6.4, are also included.

## 1. Reduction to a homogeneous multi-affine polynomial with matroid support

Write K=V_k^s or A_k^s. Choose an arbitrary finite list X=(x_1,…,x_M) of distinct points in R^d; sphere membership is not needed until rotational averaging. Define
P_X(w)=Σ_{I⊂{1,…,M}, |I|=k} K((x_i)_{i∈I}) ∏_{i∈I}w_i.
The kernel is invariant under permutations, so the order chosen for I is irrelevant. Tuples with a repeated point have volume zero (linear/affine dependence). For a finite nonnegative measure ν=Σ_i w_i δ_{x_i}, whether normalized or not, the exact identity is
I_K(ν):=∫K dν^{⊗k}=k!P_X(w).
All terms are nonnegative. If P_X≡0, its kth root is the constant zero, so there is nothing to prove for this X. Otherwise M≥k, and the support consists exactly of the indicator vectors of independent k-subsets of the represented linear matroid on x_i (for V) or the represented linear matroid on (x_i,1)∈R^{d+1} (for A). The latter is the affine-independence matroid. Since each has rank at least k, its rank-k truncation is a matroid whose bases are precisely these k-subsets.

Explicitly, the basis indicator set is M-convex: given two bases I,J and a∈I\J, symmetric basis exchange supplies b∈J\I such that both I−a+b and J−b+a are bases. This is exactly the defining simultaneous unit exchange on equal-weight integer vectors. Thus P_X is a nonzero homogeneous degree-k polynomial with nonnegative coefficients and M-convex support. It is multi-affine.

## 2. A rank-two angular kernel is conditionally negative semidefinite

Let u_1,…,u_M be unit vectors of any fixed positive-dimensional real Euclidean space. For q∈(0,1], let
L_{ij}=(1−⟨u_i,u_j⟩²)^q.
Then c^T L c≤0 for every real vector c with Σ_i c_i=0. For q=1 this is immediate from the Gram matrix of the tensors u_i⊗u_i. For 0<q<1, the binomial expansion on 0≤t<1 is
(1−t)^q=1−Σ_{m≥1} a_m t^m,  a_m=(−1)^{m+1} binom(q,m)>0.
Taking t↑1 and monotone convergence for the nonnegative series gives Σ_m a_m=1, so the same equality holds for t=1 and the series is absolutely convergent throughout [0,1]. Here binom(q,m)=q(q−1)…(q−m+1)/m!. For each m, the matrix (⟨u_i,u_j⟩^{2m})_{ij} is the positive semidefinite Gram matrix of tensor vectors u_i^{⊗2m}, in the ordinary Euclidean tensor product. Therefore, with an absolutely convergent series (finitely many i,j),
c^T L c=(Σ_i c_i)^2−Σ_{m≥1}a_m ||Σ_i c_i u_i^{⊗2m}||²≤0.
The q=1 argument is the same formula with a_1=1 and all later a_m=0.

Consequently, for any nonnegative r_i and any s=2q, the symmetric matrix H_{ij}=C r_i^s r_j^s L_{ij}, C≥0, has at most one strictly positive eigenvalue. Indeed it is nonpositive on the hyperplane Σ_i r_i^s z_i=0 (when some r_i>0). If it had a positive eigenspace of dimension at least two, that space would intersect the hyperplane in a nonzero vector, contradiction. If every r_i=0, or C=0, H is zero. This conclusion does not require any of the u_i to be distinct, and diagonal entries vanish identically.

## 3. Every degree-two partial derivative has the required Hessian signature

Take an arbitrary multiindex α of size k−2. If α repeats a variable, the derivative ∂^αP_X is zero by multi-affinity. Otherwise let J be its set of k−2 anchor indices. The derivative is quadratic and homogeneous. Entries of its Hessian are zero for repeated indices i=j or when either index belongs to J, and for distinct i,j outside J the entry is K(X_J,x_i,x_j). There is no additional factorial, because each variable appears exactly once in every contributing monomial.

### Parallelepiped kernel

If the k−2 anchors are linearly dependent, all corresponding full k-volumes vanish, so the derivative is identically zero. Otherwise put W=span{x_a:a∈J}, and let Π denote orthogonal projection to W^⊥. The exterior product formula for Euclidean volume, or Gram–Schmidt applied first to the anchors, gives
V_k(X_J,x_i,x_j) = V_{k−2}(X_J) ||Πx_i∧Πx_j||.
In detail, wedge components in W disappear because the anchor exterior product spans the highest exterior power of W; the remaining exterior factors lie in W^⊥, and the squared norm of their wedge product with the anchor product is the product of their squared norms. Put r_i=||Πx_i||, and for r_i>0 let u_i=Πx_i/r_i; choose arbitrary unit vectors in W^⊥ for zero r_i. The dimension of W^⊥ is d−k+2≥2. For i∈J the norm r_i=0 automatically. The Hessian entries are exactly
H_{ij}=V_{k−2}(X_J)^s r_i^s r_j^s (1−⟨u_i,u_j⟩²)^{s/2}.
The formula includes the diagonal and anchors because those entries are zero. The conclusion of §2 applies.

### Affine simplex kernel

If the k−2 anchors are affinely dependent, all corresponding full (k−1)-volumes vanish, so the derivative is zero. Otherwise choose one anchor x_{a_0} (there is at least one since k≥3). Let W be the span of x_a−x_{a_0} for a∈J\{a_0}, an independent list of k−3 vectors, and let Π project orthogonally to W^⊥. The simplex volume is 1/(k−1)! times the exterior norm of its k−1 edge vectors based at x_{a_0}. The same orthogonal factorization gives
A_k(X_J,x_i,x_j) = [V_{k−3}((x_a−x_{a_0})_{a∈J\{a_0}})/(k−1)!] ||Π(x_i−x_{a_0})∧Π(x_j−x_{a_0})||.
For k=3 the anchor-difference list is empty and the empty exterior norm V_0 is defined to be 1. Here dim W^⊥=d−k+3≥2. Put r_i=||Π(x_i−x_{a_0})|| and normalize to unit u_i when nonzero, with arbitrary unit choices when zero. The anchor indices yield r_i=0. The Hessian entries are exactly the weighted angular kernel of §2 with the constant in brackets raised to s; all diagonal/anchor entries are again zero. Therefore every degree-two partial derivative in either family has a real symmetric Hessian with at most one positive eigenvalue.

## 4. Root concavity on arbitrary nonnegative weights

By Brändén and Huh, *Lorentzian polynomials*, Ann. Math. 192 (2020), 821–891, https://web.math.princeton.edu/~huh/Lorentzian.pdf, Theorem 2.25, a homogeneous polynomial with nonnegative coefficients and M-convex support is Lorentzian exactly when its degree-two partial derivatives have Hessian with at most one positive eigenvalue. The hypothesis has just been checked for every degree-two partial derivative, including all zero derivatives. Thus P_X is Lorentzian. Theorem 2.30 implies log-concavity on the positive orthant, and Proposition 2.33 gives concavity of P_X^(1/k) there. Alternatively, log-concavity and positive homogeneity imply root concavity by normalizing positive vectors to the level set of P_X^(1/k) and using its convex superlevel set. Polynomial continuity and continuity of the nonnegative real kth root extend the inequality to all nonnegative weights by adding a positive vector tending to zero, including P_X=0 on boundary faces. The previously excluded identically zero P_X is trivially included.

Consequently I_K(ν)^(1/k) is a concave function of finitely supported nonnegative measures: given two such measures, simply take their union support as X in §1. This also gives all finite convex combinations by induction. Note that the root exponent is 1/k, the number of independently sampled points, for both geometric kernels and every s in the allowed range.

A shorter route after the s=2 case: Brändén–Huh Proposition 3.25 already establishes preservation of the Lorentzian property when the normalized coefficients are raised to a power in [0,1]. For a multi-affine polynomial the monomial factorials are all 1, and the coefficients of P_X at s are precisely the positive coefficients at s=2 to power s/2, with the same support (zeros remain zeros for s>0). Hence §2–3 for q=1 alone plus Proposition 3.25 prove the general range. The angular-series proof above provides a direct independent verification of the relevant Hessian property; no new abstract Lorentzian closure theorem is being asserted.

## 5. Rotation averaging and weak limits

Now the support lies on S^{d−1}. The kernels are bounded and continuous on (S^{d−1})^k: their squared values are Gram determinants (for the simplex, of differences, divided by ((k−1)!)²); square roots and nonnegative powers s are continuous, including at zero. They are invariant under each simultaneous orthogonal rotation R. Thus I_K(R_#ν)=I_K(ν).

For a finitely supported probability μ and any rotations R_1,…,R_m with nonnegative weights λ_j summing to 1, root concavity yields
I_K(Σ_j λ_j (R_j)_#μ)^(1/k) ≥ Σ_j λ_j I_K((R_j)_#μ)^(1/k) = I_K(μ)^(1/k).
The normalized Haar probability on the compact orthogonal group O(d) can be weakly approximated by finite atomic probability measures. Explicitly take finite Borel partitions of maximal diameter tending to zero, weight one representative of each nonempty positive-mass part by its Haar mass, and use uniform continuity of any continuous test function on the compact group. For each continuous f on the sphere, R↦∫f(Rx)dμ(x) is continuous by uniform continuity on the compact sphere and group. Therefore the corresponding finite mixtures of rotations of μ converge weakly to the Haar average. The Haar average is σ, since the group acts transitively and its normalized Haar pushforward at any point is the unique rotation-invariant sphere probability. For an explicit test-function identity, ∫_{O(d)}f(Rx)dR is independent of x by right invariance and transitivity, and equals ∫f dσ by integrating x against σ. Fubini applies to bounded continuous f.

Under weak convergence of probabilities on the compact sphere, their finite product probabilities also converge weakly: products of continuous functions in separate arguments give convergence by multiplying the single-variable integrals, and the algebra spanned by such products uniformly approximates every continuous function on the finite product by Stone–Weierstrass. In particular I_K is weakly continuous. Passing to the limit in the displayed root-concavity inequality shows I_K(σ)≥I_K(μ) for all finite atomic sphere probabilities. Finally approximate arbitrary Borel probability μ weakly by finite atomic probabilities (the same compact partition representative construction on the sphere). The same energy continuity gives I_K(σ)≥I_K(μ) in full generality.

This proves both entire stated conjectural families, not just fixed k, dimension, or exponent. The proof is mathematical; no machine verification or new fundamental Lorentzian theorem is claimed.

## Prior and scope references

1. Bilyk et al., *Optimal measures for multivariate geometric potentials*, primary arXiv:2303.14258, §2.5, p.8 explicitly poses these two conjectures together; their s=2 endpoints are known. https://arxiv.org/pdf/2303.14258
2. Bilyk et al., *Potential theory with multivariate kernels*, arXiv:2104.03410 (2021), §6.4, pp.19–20 poses the earlier s=1 triangle/simplex and origin-vector tetrahedron case. https://arxiv.org/pdf/2104.03410
3. Brändén and Huh, *Lorentzian polynomials*, Ann. Math. 192 (2020), 821–891, Theorem 2.25 (M-convex support and quadratic Hessians), Theorem 2.30 and Proposition 2.33 (concavity), Proposition 3.25 (normalized coefficient power closure). https://web.math.princeton.edu/~huh/Lorentzian.pdf
4. The s=1 cases also admit distinct mixed-volume/zonoid routes through classical volume inequalities; see Breiding, Bürgisser, Lerario, Mathis, *The zonoid algebra, generalized mixed volumes, and random determinants*, Adv. Math. 402 (2022), 108361, arXiv:2109.14996, especially Theorem 5.4. The present argument's application is the full fractional interval and both families. No claim that the underlying convexity machinery is new.
5. Search disclosure: this is a new application of established Lorentzian results, and may have escaped detection in another domain. Expanded title, recent-paper and indexed registry searches found no exact full prior solution. Two independent mathematical and original-scope audits passed; priority remains provisional because indexing is incomplete.

---

## Exact equality cases for fractional expected simplex and parallelepiped volumes

This strengthens the whole maximality theorem for the two Bilyk et al. convex-geometric kernels, proved above. For the original open range 0<s<2:
- V_k, 3≤k≤d: the maximizing probabilities on S^{d−1} are exactly those with uniform antipodal symmetrization, (μ+(-Id)_#μ)/2=σ.
- A_k, 3≤k≤d+1: the unique maximizing probability is σ.

The s=2 case is deliberately excluded from this equality characterization; there are nonunique isotropic and balanced isotropic optimizers at the known squared endpoint. The following proof is new strengthening beyond literal maximality and has passed two independent mathematical audits.

Let K denote V_k^s or A_k^s as appropriate. The main proof shows I_K(μ)^{1/k} is concave on finite atomic probability measures, and the same is true on all sphere probability measures by approximation of the two measures and their convex combinations, using weak continuity of the integral. Suppose μ is a maximizer, put ν=μ−σ (a finite real signed measure of total mass zero), and let C=I_K(σ)>0; positivity follows from an open set of independent vector/affine-point tuples of the permitted size. Since every mixture σ+tν, 0≤t≤1, is a probability measure and both endpoints achieve the global maximum, root concavity forces I_K(σ+tν)=C throughout the interval. This expression is a polynomial of degree at most k in t, by multilinearity of the product integral of the symmetric kernel. Its first and second coefficients vanish:
∫K(x,z_1,…,z_{k−1})dν(x)dσ^{k−1}(z)=0,
∫K(x,y,z_1,…,z_{k−2})dν(x)dν(y)dσ^{k−2}(z)=0.
Both identities are exact.

### 1. Strict projective two-point energy

For q=s/2∈(0,1) and a finite real signed measure η on a real projective space RP^{h−1}, h≥2, use unit representatives and L([u],[v])=(1−⟨u,v⟩²)^q. The function is well defined and continuous. If η has zero total mass, then
∫∫ L dη dη = −Σ_{m≥1} a_m ||∫u^{⊗2m}dη([u])||² ≤0,
where each a_m>0 and Σa_m=1, by the binomial expansion in the main proof. The even tensor vector is itself well defined on projective points; termwise integration is justified by uniform absolute convergence and finite total variation. Equality forces every displayed tensor moment to vanish. Together with zero total mass, this forces η=0: every even polynomial restricted to the unit sphere integrates to zero upon pullback to projective space, and these restrictions are dense in continuous even functions by Stone–Weierstrass and taking the even part of approximants. Equivalently, polynomial functions generated by the entries of uu^T separate projective points and contain constants.

A useful consequence requiring no initial zero-mass assumption is: if ∫L([u],[v]) dη([u])=0 for every [v], then η=0. Integrate the zero potential in [v] against projective uniform probability. By rotational invariance and h≥2, ∫L([u],[v])d[v] is a strictly positive constant independent of [u]. Hence η total mass is zero. Integration of the zero potential against η now gives zero energy, and the strictness result applies.

### 2. Parallelepiped equality characterization

For fixed x,y on the sphere, condition the k−2 remaining inputs to be independently uniform. When x,y are independent, wedge/orthogonal-projection factorization gives
V_k(x,y,z_1,…,z_{k−2})^s= V_2(x,y)^s V_{k−2}(Π z_1,…,Π z_{k−2})^s,
where Π projects orthogonally off span{x,y}. The expected second factor is a positive constant c_{d,k,s} independent of the two-dimensional subspace by orthogonal invariance; it is positive since d−2≥k−2 and suitable independent projections have an open set of positive σ-measure. When x,y dependent the k-volume is zero, so the averaged kernel is exactly c_{d,k,s}(1−⟨x,y⟩²)^q for all x,y. Thus the vanishing second coefficient above is precisely zero energy for the signed projective pushforward η of ν, whose total mass is zero. Section 1 gives η=0. Equality of the projective pushforwards of μ and σ is equivalent to equality of the antipodal symmetrization of μ and σ: test every even continuous sphere function and observe that symmetrized measures have identical integrals of odd functions, namely zero. Conversely, V_k^s is unchanged by sign reversal of each input separately, so any μ with uniform symmetrization gives precisely the uniform energy. This proves the exact V characterization.

### 3. Equality propagation through anchored Hessians for simplex volumes

We now take K=A_k^s. For a tuple A=(a_1,…,a_r) of sphere points, 0≤r≤k−2, define the symmetric bilinear form on finite real signed sphere measures
B_A(ξ,ζ)=∫K(a_1,…,a_r,x,y,z_1,…,z_{k−r−2})dξ(x)dζ(y)dσ^{⊗(k−r−2)}(z).
Here empty tuples/products have their usual meaning. The following two facts hold.

(a) Every finite-dimensional restriction of B_A has positive index at most one. If the anchors are affinely dependent, K(A,…) is identically zero and this is immediate. Otherwise use finite atomic approximations to σ and to any finite list of signed measures whose restriction is under consideration, taking the union of all their supports with the exact anchor points. For each approximation, the polynomial P_X of the main proof is Lorentzian (or identically zero), and so is its r-fold coordinate derivative in the distinct anchor indices (closure under coordinate derivatives, part of the definition/characterization of Lorentzian polynomials). The resulting homogeneous polynomial in nonnegative weights has degree m=k−r≥2 and is exactly 1/m! times the anchored integral with all remaining m inputs from the corresponding atomic measure. This follows from permutation symmetry, and every tuple containing repeated points or any repeated fixed anchor having zero volume. Its Hessian evaluated at the nonnegative σ-weights, applied to arbitrary signed weight vectors ξ,ζ, is exactly B_A(ξ,ζ)/(m−2)! with the σ integrals replaced by the chosen atomic approximation. Brändén–Huh, *Lorentzian polynomials*, Theorem 2.16 (every nonzero Lorentzian polynomial Hessian at a positive point has exactly one positive eigenvalue), and continuity from the positive orthant to boundary weights, show that this finite Hessian has at most one positive eigenvalue; the identically zero case is immediate. Restricting a real symmetric quadratic form cannot increase positive index.

For completeness, the atomic approximations may be constructed simultaneously by finite Borel partitions of mesh tending to zero and pushing each measure to a representative point in each part. The signed measures have uniformly bounded total variation under this operation, and integrals against continuous tests converge by uniform continuity. Integrals of K against products of the approximating signed/nonnegative probabilities converge as well, by Stone–Weierstrass of finite products of separate continuous tests and the uniform total-variation bounds. Thus each entry of the finite matrix of the resulting restricted bilinear form converges to its counterpart in B_A. A limit of symmetric matrices with at most one strictly positive eigenvalue still has that property; this follows from continuity of ordered eigenvalues, or uniform positivity on a hypothetical two-dimensional positive subspace. This proves (a) for every finite-dimensional restriction.

(b) If A is affinely independent, B_A(σ,σ)>0: one can extend its r points to k affinely independent sphere points because the sphere affinely spans R^d and k≤d+1. For r=0 and r=1 independence is automatic. Continuity gives a nonempty open subset of completions on which K>0, and σ has full support. Hence when B_A(ξ,σ)=0, (a) implies B_A(ξ,ξ)≤0, since otherwise span{σ,ξ} would be a two-dimensional positive subspace. Moreover, in the equality case B_A(ξ,ξ)=0, B_A(ξ,ζ)=0 for every finite signed ζ. To see this for arbitrary ζ, subtract its B_A projection onto σ, i.e. put ζ'=ζ−B_A(ζ,σ)σ/B_A(σ,σ). On the orthogonal complement of σ the quadratic form is nonpositive by (a), on every finite-dimensional subspace. Evaluating B_A(ξ+tζ',ξ+tζ')≤0 for all real t with zero constant term gives B_A(ξ,ζ')=0. Adding back the σ-component gives the assertion. If A is dependent the entire bilinear form is zero, so the same conclusion is trivially available.

We claim B_A(ν,ζ)=0 for every anchor tuple of length r≤k−2 and every finite signed ζ. For r=0, the first and second polynomial coefficients above give B_empty(ν,σ)=B_empty(ν,ν)=0, so (b) proves the claim. Suppose the claim holds at length r<k−2, and fix any length-r A. For every a∈S^{d−1}, the defining integrals give
B_{(A,a)}(ν,σ)=B_A(ν,δ_a)=0.
By (b) and the dependent-anchor zero case, B_{(A,a)}(ν,ν)≤0. Integrating this continuous function of a against σ gives B_A(ν,ν)=0, by Fubini and symmetry. Since σ has full support and the function is everywhere nonpositive, it is identically zero for every a. Then (b) applied to the child anchors (or the dependent zero case) yields B_{(A,a)}(ν,ζ)=0 for every ζ. This completes the induction. Continuity in a follows directly from continuity of K on the compact product and finite total variation, including at all degenerate anchor configurations.

In particular for each affinely independent list A of k−2 anchors and each y on the sphere,
∫ A_k(A,x,y)^s dν(x)=0.    (∗)
The constant positive anchor volume factor can be divided out in this equation.

### 4. Tangent anchor limits and projective stereographic projections

Choose any sphere point a and any (k−3)-dimensional subspace W of its tangent hyperplane a^⊥. For k=3, W={0}, with one fixed anchor a and nothing to take a limit of. For k≥4, choose an orthonormal basis w_1,…,w_{k−3} for W and, for ε>0 sufficiently small, take the k−2 sphere anchors
a_0=a,  a_j^ε=cos ε · a + sin ε · w_j  (1≤j≤k−3).
Their anchor differences are linearly independent, since their projections onto a^⊥ are the independent vectors sin ε · w_j. Their span W_ε tends to W in the sense that the orthogonal projections converge in norm: divide each difference by sin ε to obtain vectors tending to w_j, and express the projection onto their span using the inverse of their Gram matrix, which tends to identity. Write Π_ε for projection to W_ε^⊥ and Π for projection to W^⊥. Apply the wedge-product factorization for affine A_k from the main proof to (∗) and divide by the strictly positive anchor constant. This gives for every y
∫ ||Π_ε(x−a)∧Π_ε(y−a)||^s dν(x)=0.
Passing ε↓0 yields the identical equation with Π, by uniform convergence of projected differences/wedge norms on the compact sphere and continuity of the power, or bounded dominated convergence. This equation also holds directly for k=3. Put U=W^⊥=span{a}⊕V with V=W^⊥∩a^⊥, where dim V=d−k+2≥1 and dim U≥2. For x≠a put
t(x)=1−⟨a,x⟩>0,  z(x)=P_{a^⊥}x/t(x)∈a^⊥,
q(x)=Π(x−a)=t(x)(−a+P_V z(x)),  r(x)=||q(x)||.
The map z is stereographic coordinates on the punctured sphere with image all a^⊥. Its inverse at z is ((||z||²−1)/(||z||²+1))a + 2z/(||z||²+1), verified by direct substitution. Thus r(x)>0 for x≠a, and the projective directions [q(x)] range over all projective directions in U with a-component nonzero: normalize that component to −1 to get a vector −a+v with v∈V, and choose x having z(x)=v. These directions form a dense open projective chart.

Define the finite signed measure η on RP^{dim U−1} as the pushforward from the punctured sphere of the signed measure r(x)^s ν. (The weight is continuous bounded on the sphere, zero at a.) The limiting equation above for every y≠a factors as
r(y)^s ∫ L([u],[q(y)])dη([u])=0.
After division by r(y)^s and using continuity of the potential, the potential of η vanishes on the whole projective space, since it vanishes on the dense chart just identified. Section 1 now shows η=0. This conclusion is valid for every tangent W of the specified dimension.

Consider on the punctured sphere the finite signed measure t(x)^s ν; its stereographic pushforward to a^⊥ is a finite signed measure λ. For each W as above let V=W^⊥∩a^⊥, of dimension d−k+2. On the projective chart, the homeomorphism [−a+v]↔v identifies η with the measure on V obtained by pushing forward (1+||P_V z(x)||²)^{s/2} t(x)^s ν, because
r(x)^s=t(x)^s (1+||P_V z(x)||²)^{s/2}.
Equivalently the chart measure is (1+||v||²)^{s/2}(P_V)_#λ. This weighted measure is finite: its total variation is bounded by ∫r(x)^s d|ν|(x), which is finite. Since η=0, multiplying the chart measure by the everywhere positive bounded inverse weight (1+||v||²)^{−s/2} gives (P_V)_#λ=0.

As W ranges over all (k−3)-dimensional subspaces of a^⊥, V ranges over all (d−k+2)-dimensional subspaces of a^⊥. This dimension is ≥1, so every line in a^⊥ lies in such a V. The corresponding one-dimensional projections of λ are therefore all zero. The Fourier transform of λ vanishes at every frequency (take a V containing that frequency, and integrate the exponential test over the zero projected measure). By uniqueness of the Fourier transform of finite real signed Borel measures on Euclidean space, λ=0. Equivalently use the signed version of the Cramér–Wold theorem, obtained from the probability version after normalizing the Jordan parts when they have equal nonzero mass. They do have equal mass because λ total mass is zero from any projected measure. Stereographic coordinates are a homeomorphism, hence t(x)^s ν vanishes as a signed measure outside a. Since t(x)>0 there, restricting to t(x)≥1/n and dividing by the bounded inverse there, then taking n→∞, shows ν restricted to the punctured sphere is zero. Thus ν is supported only at a. Its total mass equals μ(S)−σ(S)=0, so ν=0. This proves μ=σ, giving the exact affine-simplex uniqueness for every 0<s<2.

### Scope and verification

This uses the Lorentzian theorem and its standard Hessian property as explicitly cited in the companion maximality proof. No new abstract Lorentzian theorem is claimed. The new equality propagation is a mathematical argument; no Lean compilation has been performed. It covers the full conjectural range but is stronger than the original literal maximality question (no uniqueness required there). Two independent mathematical audits passed.
