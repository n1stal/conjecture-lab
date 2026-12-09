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