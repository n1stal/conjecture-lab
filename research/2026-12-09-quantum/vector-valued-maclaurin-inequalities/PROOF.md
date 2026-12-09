# The vector-valued Maclaurin inequalities in every dimension and all nonnegative exponents

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.
## Full proof of the inequality in Brazitikos–McIntyre Conjecture 1, and exact corrected equality cases

### Original scope and prior art
S. Brazitikos and F. McIntyre, *Vector-Valued Maclaurin Inequalities*, arXiv:2102.05900v1 (February 11, 2021), https://arxiv.org/pdf/2102.05900, published Commun. Contemp. Math. 24(6) (2022), 2150044, DOI https://doi.org/10.1142/S0219199721500449. Conjecture 1 (arXiv p.3, lines289–320) asks for arbitrary vectors v_1,...,v_m in R^d, integers 2≤k≤d≤m, and every p∈[0,∞], whether
 [ (1/binom(m,k)) Σ_{|S|=k} ||∧_{i∈S}v_i||^p ]^{1/(pk)}
 ≤ [ (1/binom(m,k−1)) Σ_{|T|=k−1} ||∧_{i∈T}v_i||^p ]^{1/[p(k−1)]}.   (1)
At p=0,∞ the displayed expressions are interpreted by their power-mean limits, as the authors themselves do in Theorems 3 and 4. Conjecture 1's inequality includes all generating-vector counts m≥d and does not assume general position or spanning. It is restated in McIntyre's 2021 Edinburgh doctoral thesis, *Multilinear geometric inequalities*, Conjecture 6.9 (repository https://era.ed.ac.uk/items/e8deee1a-b5a7-49e9-8a1f-fec365a62eec), with unsuccessful Alexandrov–Fenchel and Muirhead approaches in sections 6.4–6.5. It also appears in the 2021 Oberwolfach report OWR-2021-59 p3258 (restricted d-vector form), and as Conjecture 1 in Joós–Lángi, *Isoperimetric problems for zonotopes*, arXiv:2206.03204v2 https://arxiv.org/pdf/2206.03204, Mathematika (2023), DOI 10.1112/mtk.12191. Known cases in the original were p=0,∞, p=2 for m=d, p=1 for m=d and k=2,3,d, and certain k=4 cases in dimensions 5,6; also an approximation with factor strictly between 1 and 2. Joós–Lángi add special cases. The inequality in (1) is a headline conjecture, not a special-case finite instance. We prove it in its entire original range.

The original text also prints equality iff the list is an orthonormal basis and m=d. Taken literally this cannot be true because (1) is homogeneous: scaling all vectors of any orthonormal basis by a common positive factor still gives equality. Furthermore rank-deficient zero equalities and the equality cases at p=0 and p=∞ differ. This paper gives the genuine sharp equality conditions in each case instead, not a cosmetic typo-based counterexample. In particular for 0<p<∞, nonzero equality holds precisely for pairwise orthogonal vectors of one common positive length, so m=d. For lists normalized to all unit lengths with positive right-hand side, this is exactly the intended orthonormal equality statement in the paper. The separate stronger Newton-type inequalities mentioned in source eq(3) are not claimed here.

The proof applies a relative-entropy shadow contraction, which is a special case of the much more general known entropy contraction of strongly log-concave distributions: Mary Cryan, Heng Guo, Giorgos Mousa, *Modified log-Sobolev inequalities for strongly log-concave distributions*, arXiv:1903.06081v4 https://arxiv.org/pdf/1903.06081, Lemma 11, pp10–11. The uniform measure on subsets of fixed cardinality is the uniform matroid basis distribution. That lemma with the standard entropy-density identification already supplies the contraction with coefficient (k−1)/k. We therefore explicitly credit their prior general principle; the new application to the conjectured normalized exterior-power inequality is distinct. We provide below a short self-contained elementary proof of the needed special case and its strict equality condition, without requiring log-concavity machinery. The local determinant inequality is the classical Szász inequality already used by Brazitikos–McIntyre for p=0 and ∞. The new bridge combines it with a weighted finite shadow inequality valid for sampling *without* replacement, retaining the exact binomial normalizations.

An expanded search by exact title/author, Conjecture 1, thesis Conjecture 6.9, vector Maclaurin + entropy/Szász/Brascamp–Lieb, later citations, 2025–2026 arXiv, and indexed aiXiv, EvidencePress, Hexagon, TrureTuring, Conjectures.io, Palomar, LTS, IsItSolved, MathDB found no direct prior proof in the full original scope. Absence of a web match is not proof of priority. The 2024 Fradelizi–Madiman–Meyer–Zvavitch zonoid volume paper arXiv:2206.02123 discusses vector Maclaurin as motivation for other zonoid inequalities, not the all-p normalized inequality established here.

## 1. Finite shadow entropy lemma (self-contained)

Let 2≤k≤m. Write U_j for the uniform distribution on the j-element subsets of [m]. For any probability distribution Q_k on k-element subsets, sample S according to Q_k and order its k distinct elements by a uniformly random permutation, obtaining X_1,...,X_k. This sequence is exchangeable, and for j≤k the law Q_j of the unordered first j elements is the j-element shadow distribution obtained by uniformly deleting k−j elements of S. Its actual relative entropy satisfies
 D(Q_j || U_j) = log binom(m,j) − H(Q_j)
               = log[(m)_j] − H(X_1,...,X_j),               (2)
where (m)_j=m(m−1)...(m−j+1), because conditional on the unordered first-j set the order is uniform over its j! permutations. Here H denotes Shannon entropy with natural log and 0log0=0; D(P||Q)=Σ_x P(x) log[P(x)/Q(x)] over positive P(x).

For i=1,...,k put
 h_i=H(X_i | X_1,...,X_{i−1}),
 d_i=log(m−i+1)−h_i.
By the entropy chain rule (2) equals Σ_{i≤j}d_i.

Claim: d_{i+1}≥d_i for every i<k. Fix a prefix of length i−1 with positive probability. The remaining universe has N=m−i+1≥2 elements. Conditional on that prefix, the pair (X_i,X_{i+1}) is exchangeable and distinct, with common marginal q on those N elements. Its joint law P is supported on the event E={a≠b}. Its conditional mutual information is
 I(X_i; X_{i+1} | prefix)= D(P || q⊗q).
For any law P supported on E, we have the elementary identity
 D(P || q⊗q) = D(P || (q⊗q)(·|E)) − log[(q⊗q)(E)] ≥ −log[(q⊗q)(E)].
Here (q⊗q)(E)>0: otherwise q would be a point mass, impossible for an exchangeable distinct pair. The divergence is nonnegative by Jensen's inequality (or log t≤t−1). Since Σ_a q_a²≥1/N by Cauchy–Schwarz,
 I(X_i;X_{i+1}|prefix) ≥ −log(1−Σ_a q_a²) ≥ log[N/(N−1)].
This lower bound remains valid even if some q entries vanish. Averaging over the prefix, and using exchangeability to identify H(X_{i+1}|prefix)=H(X_i|prefix)=h_i after averaging, yields
 h_i−h_{i+1} ≥ log[(m−i+1)/(m−i)].
This is exactly d_{i+1}≥d_i.

Thus the means of the initial segments of the nondecreasing sequence d_i are nondecreasing:
 D(Q_{k−1} || U_{k−1})/(k−1) ≤ D(Q_k || U_k)/k.        (3)
Equality in (3) forces d_1=...=d_k: d_k equals the average of d_1,...,d_{k−1} and is at least each. In particular d_1=d_2. The preceding argument at the empty prefix then forces equality in Σq_a²≥1/m, so the common singleton marginal is uniform, h_1=log m, d_1=0. Therefore D(Q_k||U_k)=Σd_i=0, implying Q_k=U_k. Conversely U_k gives equality. We have proved both the contraction and its strict equality condition in all dimensions 2≤k≤m, not merely an asymptotic with-replacement bound.

## 2. Weighted shadow inequality

For arbitrary nonnegative f on (k−1)-subsets put
 g(S)=∏_{i∈S} f(S\{i})^{1/(k−1)}   for |S|=k.
Then
 E_{S∼U_k} g(S) ≤ (E_{T∼U_{k−1}} f(T))^{k/(k−1)}.       (4)

If f≡0 this is immediate. If f is nonzero but g≡0 the inequality is strict. Otherwise Z=E_{U_k}g>0, and define the probability Q_k by density g/Z with respect to U_k. It is supported where g>0. Under its shadow Q_{k−1}, all f values on the support are positive. Since deleting a uniform element of S produces the shadow,
 E_{Q_k} log g = (k/(k−1)) E_{Q_{k−1}} log f.
The definition of Q_k gives log Z=E_{Q_k}log g−D(Q_k||U_k). Apply (3) to get
 log Z ≤ (k/(k−1))[E_{Q_{k−1}}log f−D(Q_{k−1}||U_{k−1})]
       ≤ (k/(k−1)) log E_{U_{k−1}} f.
The last step is the elementary Gibbs variational inequality: for any nonnegative f with positive normalization, define R(T)=U_{k−1}(T)f(T)/E_U f. Then
 E_P log f−D(P||U)=log E_U f−D(P||R) ≤ log E_U f
for P supported where f>0. Exponentiating proves (4).

If f is nonzero and equality in (4) holds, both variational steps are equalities. In particular (3) forces Q_k=U_k, so Q_{k−1}=U_{k−1}. Equality in Gibbs then forces R=Q_{k−1}, i.e. f is a positive constant on all (k−1)-sets. Conversely any constant f≥0 realizes equality. All zeros and finite support issues have been handled before any logarithms.

## 3. Local exterior-power inequality from Gram minors

For a vector list v_1,...,v_m, set V(S)=||∧_{i∈S}v_i||, the nonnegative actual Euclidean parallelotope volume. For a k-element index set S its k×k Gram matrix G=(⟨v_i,v_j⟩)_{i,j∈S} satisfies V(S)^2=det G. Its (k−1)-volume minors satisfy V(S\{i})²=det G_{-i}.

For positive definite G, the diagonal-cofactor formula gives det G_{-i}=det G (G^{-1})_{ii}; Hadamard's determinant inequality for the positive definite inverse yields
 ∏_{i∈S} det G_{-i} = (det G)^k ∏_{i∈S} (G^{-1})_{ii}
                    ≥ (det G)^k det(G^{-1})
                    = (det G)^{k−1}.
Taking nonnegative square roots shows
 V(S)^{k−1} ≤ ∏_{i∈S} V(S\{i}).                    (5)
For singular G the left side is zero, so (5) still holds. In the positive definite case equality holds precisely when G^{-1} is diagonal by the equality condition in Hadamard, equivalently G is diagonal or the k vectors are nonzero pairwise orthogonal. This provides a self-contained version of the local Szász inequality with exact equality, independent of any conjectural geometry.

## 4. All finite positive exponents and equality

Fix 0<p<∞. For each (k−1)-set T put f(T)=V(T)^p. Equation (5) implies pointwise
 V(S)^p ≤ ∏_{i∈S} f(S\{i})^{1/(k−1)}.
Average over U_k and apply (4):
 E_{U_k} V(S)^p ≤ (E_{U_{k−1}} V(T)^p)^{k/(k−1)}.
Taking the positive power 1/(pk) proves precisely (1), with coefficient 1 and the exact original binomial normalizations.

The complete equality characterization at 0<p<∞ is:
* If the rank of the entire list is ≤k−2, both sides vanish and equality holds.
* If rank=k−1, then the left side vanishes and the right is positive, hence strict.
* If rank≥k, the left side is positive. Equality in (1) forces equality in both averaging inequalities. By (4), f is a positive constant; hence all (k−1)-volumes are the same positive c. Since all g(S)>0 and each pointwise (5) is an inequality, equality of their averages forces equality at every k-set. Then each V(S)>0 and each k-set is positive definite and orthogonal by (5). Every pair of vectors extends to some k-set, since m≥k, so the entire list consists of m nonzero mutually orthogonal vectors in R^d. Thus m≤d; with m≥d this gives m=d. And all products of k−1 different vector lengths equal c. For any distinct indices i,j choose k−2 other indices avoiding them (possible because m≥k), compare the products formed by adjoining i versus j, and cancel their positive common factors. The lengths coincide. Conversely such an orthogonal equal-length basis realizes equality in all finite exponents, as is immediate by computing each parallelotope volume. This is the exact scale-invariant correction of the printed equality wording.

## 5. Endpoint exponents and their exact equality

As p→∞ finite power means tend to the maximum; as p→0+, they tend to the geometric mean, interpreted as zero if *any* term vanishes. Thus (1) holds at both endpoints by limits. We give direct equality cases, because the positive finite-exponent classification does not persist at the endpoints.

At p=0, if some (k−1)-set is dependent, then its volume is zero and any extension to a k-set is dependent. Both geometric means vanish. Conversely this is the only zero equality condition: if all (k−1)-volumes positive but some k-volume zero, strict. When all volumes on both layers are positive, multiply (5) over all k-sets. Every (k−1)-set is counted m−k+1 times; the binomial identity k binom(m,k)=(m−k+1)binom(m,k−1) gives (1) at p=0. Equality requires equality in each positive factor, so every k-set orthogonal, equivalently the entire list is an orthogonal basis (m=d) with arbitrary positive lengths. Conversely any such basis yields equality at p=0, regardless of unequal lengths, by the same product identity.

At p=∞, put M_r=max_{|T|=r} V(T). If M_{k−1}=0 then rank≤k−2 and equality. If M_{k−1}>0 and M_k=0, strict. Otherwise choose a maximizing k-set S. Equation (5) implies
 M_k ≤ (∏_{i∈S}V(S\{i}))^{1/(k−1)} ≤ M_{k−1}^{k/(k−1)}.
Equality in (1) requires both inequalities to be equalities, hence S is a nonzero orthogonal k-set and all its deleted (k−1)-volumes equal M_{k−1}. Orthogonality and cancellation of products imply all k vectors in this chosen set have the same positive length ℓ=M_{k−1}^{1/(k−1)}. Conversely if the list contains such an equal-length orthogonal k-set of length ℓ and every (k−1)-volume in the whole list is ≤ℓ^{k−1}, then M_k≥ℓ^k and (5) bounds M_k≤ℓ^k, giving equality. Other vectors need not be orthogonal. This is a complete endpoint condition, not merely a necessary one.

In particular, the inequality in the original Conjecture 1 is affirmative in every requested dimension, every m, every k, and every p∈[0,∞]. Its equality statement is corrected explicitly above; no claim of uniform orthonormality at the endpoints or on rank-deficient lists.

## 6. Consequence for the original geometric motivation
For p=1, apply the wedge formula for intrinsic volumes of a zonotope Z=Σ_i[−v_i/2,v_i/2]:
 V_j(Z)=Σ_{|S|=j} V(S).
Then the original conjectured sharp geometric Maclaurin inequality (source eqs(4) and (18)) is exactly
 (V_k(Z)/binom(m,k))^{1/k} ≤ (V_{k−1}(Z)/binom(m,k−1))^{1/(k−1)}.
For full-dimensional lists it has equality precisely for m=d orthogonal equal-length generators, i.e. a cube. It holds for arbitrary generating-vector counts, not just parallelotopes. Taking k=d for m=d recovers the known cube surface/volume inequality. This solves the vector-valued Maclaurin conjecture; it does not assert the stronger normalized Newton log-concavity in source eq(3), which is not logically implied by the theorem.

Native Lean verification is pending. Priority for the geometric application is provisional.

## Sharp vector-valued Newton inequalities by Lorentzian principal-minor powers

Released December 9, 2026 after two independent supplementary audits. This is a stronger associated result for Brazitikos–McIntyre 2021/22, jointly complementary to the independent all-p Maclaurin proof above. It settles the original stronger displayed Newton inequality (3) at p=1, and establishes it throughout 0<p≤2. Do not claim Newton for p>2. Native Lean verification is pending.

## 1. Exact source and scope

S. Brazitikos and F. McIntyre, “Vector-Valued Maclaurin Inequalities”, arXiv:2102.05900v1, https://arxiv.org/pdf/2102.05900, Commun. Contemp. Math. 24(6) (2022) 2150044. Their Conjecture1 asks the normalized Maclaurin inequalities for arbitrary m vectors in R^d, m≥d, and p∈[0,∞]. The following stronger vector-valued Newton inequality is explicitly displayed as equation(3), arXiv page 3 lines323–361, as the natural desired statement for p=1:
\[
\left(\frac{\sum_{|S|=k}\|\bigwedge_{i\in S}v_i\|}{\binom{m}{k}}\right)^2\ge
\frac{\sum_{|S|=k-1}\|\bigwedge_{i\in S}v_i\|}{\binom{m}{k-1}}
\frac{\sum_{|S|=k+1}\|\bigwedge_{i\in S}v_i\|}{\binom{m}{k+1}},\qquad 2\le k\le d-1.
\]
The thesis of McIntyre (2021) treats this explicitly as equation(6.6) and discusses attempted Alexandrov–Fenchel approach §6.4. This is stronger than merely monotonic kth roots and retains **m**, the number of generating vectors, in all binomial normalizations. We establish the whole all-m,d,k inequality, not a ball-normalized AF substitute. More generally put V(S)=actual Euclidean wedge volume, V(empty)=1; for every real p in (0,2], the sequence
\[
a_k(p)=\binom{m}{k}^{-1}\sum_{|S|=k}V(S)^p\quad (k=0,\ldots,m)
\]
is log-concave, i.e. a_k²≥a_{k−1} a_{k+1} for every 1≤k<m. This includes rank-deficient and repeated/zero vectors, with 0^p=0. At p=1 this proves exactly the stronger original equation(3), and all original Maclaurin inequalities in p∈(0,2] follow by log-concavity and a_0=1. The independent entropy proof above covers all p, including >2 and equality/endpoints. We do not claim the stronger Newton statement for p>2.

Main prior mathematical tool: P. Brändén and J. Huh, “Lorentzian polynomials”, Annals of Mathematics 192 (2020), 821–891, DOI 10.4007/annals.2020.192.3.4, arXiv:1902.03719v8, https://arxiv.org/pdf/1902.03719. Use their Theorem2.25 (local quadratic criterion and M-convex support), Theorem2.10 (nonnegative linear substitutions), closedness of Lorentzian class, and Example2.26 (bivariate characterization as ultra log-concavity of coefficients). These are established prior, not claimed novel. The determinant squared p=2 case is classical via principal-minor determinant polynomial. The new bridge is direct Schur-complement matrix domination for fractional wedge powers and the exact ordinary homogenization needed to preserve binomial normalization. Searches exact vector-valued Newton, authors/title, Lorentzian principal-minor fractional powers, zonotope normalized intrinsic volumes and 2025–26 recent work found no direct proof of this exact statement. Priority provisional; registry-wide coverage incomplete. Related current work on mixed volume zonotope inequalities is credited, no overlap identified.

## 2. Signed projective chord kernel domination

For arbitrary unit real vectors u_1,...,u_M and 0<p≤2, let K be the symmetric M×M matrix
\[
K_{ij}=(1-\langle u_i,u_j\rangle^2)^{p/2}.
\]
So K_ii=0. We prove the **full Loewner matrix inequality**
\[
K\preceq \frac{M-1}{M}J_M,\qquad J_M=\mathbf1\mathbf1^T. \tag{A}
\]
This is stronger than merely conditional negativity (zero-sum coefficients) and is essential for the exact binomial factors.

Write a=p/2∈(0,1]. The binomial power series
\[
1-(1-t)^a=\sum_{l\ge1}c_l t^l,\qquad 0\le t\le1,
\]
has all c_l≥0, where c_l=(-1)^{l+1}\binom{a}{l}; for a=1 only c_1=1. Series identity on 0≤t<1 is the ordinary generalized binomial theorem, and ∑ c_l=1 by monotone convergence as t↑1. Thus the equality also holds at t=1. Put T_l=(⟨u_i,u_j⟩^{2l})_{i,j}. Then J−K=∑_l c_l T_l entrywise, all finite entries converge absolutely.

For **arbitrary signed real coefficients** b_i, let w_i=u_i^{⊗ l} be unit tensors in the real tensor-product Hilbert space. Their inner products satisfy ⟨w_i,w_j⟩=⟨u_i,u_j⟩^l. The symmetric operator Z=∑ b_i w_i w_i^T has rank at most M, trace ∑ b_i, and Frobenius norm squared
\[
\|Z\|_F^2=\sum_{i,j}b_i b_j\langle w_i,w_j\rangle^2=b^TT_l b.
\]
By Cauchy–Schwarz on its real nonzero eigenvalues (no positivity of Z required), (tr Z)^2≤rank(Z)·||Z||_F²≤M||Z||_F². Therefore T_l≽J/M for every l. Averaging by c_l gives J−K≽J/M, proving (A). This works for dependent/repeated unit vectors and is not a maximization over nonnegative masses.

## 3. Homogeneous polynomial with ordinary wedge-power coefficients

Define degree-m polynomial in m+1 variables
\[
F(x_0,x_1,\dots,x_m)=\sum_{S\subseteq[m]}V(S)^p\,x_0^{m-|S|}\prod_{i\in S}x_i.
\]
We claim F is Lorentzian for every vector family and 0<p≤2. There is **no factorial or binomial normalization of these coefficients before forming F**; that precise choice is what makes its bivariate specialization give the original Newton bounds.

First assume all m vectors are linearly independent (ambient dimension may exceed m, which is permitted for this auxiliary proof). Then all V(S)>0; the support consists of exponent tuples (m−|S|,1_S) for all subsets. This is an M-convex set: for two such exponent vectors α,β and coordinate i with α_i>β_i, if i=0 choose j≥1 with α_j<β_j (exists by equal total degrees), exchange one unit between coordinates 0,j in both vectors, preserving support. If i≥1 and α_0<β_0, choose j=0; α_i=1,β_i=0 and β_0≥1 ensure exchange. Otherwise total-degree equality forces some j≥1 with α_j<β_j, and exchange the indicators i,j. These are precisely the exchange axioms. Thus use BH Theorem2.25: it suffices that every partial derivative of total order m−2 have quadratic Hessian with at most one positive eigenvalue (or identically zero).

Since F is multiaffine in x_i,i≥1, a partial derivative involving a repeated such variable is zero. Otherwise use distinct index set I⊂[m], |I|=s≤m−2, differentiating once in each x_i,i∈I and m−2−s times in x_0. Put M=m−s≥2. Exactly terms S=I∪T with |T|≤2 survive. Let P_I orthogonally project onto (span{v_i:i∈I})^⊥, and for remaining j define l_j=||P_I v_j||>0 and unit u_j=P_I v_j/l_j. Orthogonal Gram decomposition or exterior-product factorization gives
V(I+j)=V(I)l_j,
V(I+i+j)=V(I)l_i l_j sqrt(1−⟨u_i,u_j⟩²).
These follow by subtracting projection onto span I from the additional columns, which leaves the wedge unchanged; the remaining orthogonal wedge multiplies volumes.

Divide the differentiated quadratic by the positive scalar (M−2)! V(I)^p. Its terms are precisely
\[
\tfrac12 M(M-1)x_0^2+(M-1)x_0\sum_{j\notin I}l_j^p x_j
+\sum_{i<j,\ i,j\notin I}l_i^p l_j^p K_{ij}x_i x_j.
\]
Factorials are exact: after differentiating x_0^{m−|I∪T|}, the multiplicative factor is (M−|T|)!/(2−|T|)!, and each indicated x_i derivative contributes 1. The Hessian in variables x_0 and remaining x_j, after congruence scaling each j-coordinate by 1/l_j^p, is
\[
\begin{pmatrix}M(M-1)&(M-1)\mathbf1^T\\(M-1)\mathbf1&K\end{pmatrix}.
\]
Its top-left entry is strictly positive. By (A) its corresponding Schur complement is
K−[(M−1)/M]J≼0.
By Sylvester inertia law, this block matrix has exactly one positive eigenvalue (other eigenvalues nonpositive). Any variables already differentiated have zero Hessian rows; they do not change positive inertia. This verifies all quadratic derivatives. BH gives F Lorentzian.

For an arbitrary family, including span dimension <m, replace v_j by (v_j,ε e_j) in the orthogonal direct sum with R^m. For every ε>0 these m vectors are linearly independent, so the proven result applies. Exterior volumes V_ε(S) converge to V(S) as ε→0, since their Gram entries converge and the nonnegative determinant square root continuous. Taking power p>0 preserves convergence, including zeros. F_ε→F coefficientwise, and the Lorentzian class is closed (definition in BH and Theorem2.25), so F Lorentzian. This avoids assuming nonzero projected vectors or full rank in the literal original statement.

## 4. Exact Newton specialization and consequence

Under the nonnegative linear substitution x_i=t for all i≥1 and x_0=s, BH Theorem2.10 ensures the bivariate homogeneous polynomial
\[
F(s,t,\ldots,t)=\sum_{k=0}^m\left(\sum_{|S|=k}V(S)^p\right)s^{m-k}t^k
\]
is Lorentzian. BH Example2.26 states exactly that the coefficient sequence of a degree-m bivariate Lorentzian polynomial is nonnegative and ultra log-concave (with no internal zeros), meaning its coefficients divided by binom(m,k) are log-concave. Hence a_k(p)^2≥a_{k−1}(p)a_{k+1}(p) for all k. No binomial factor was lost during homogenization; this is literal desired equation(3) at p=1. For m≥d all ranks, k up to d follows; for k>d coefficients are zero as they should be.

At p=1, via classical intrinsic-volume identity for zonotope Z=Σ_i[-v_i/2,v_i/2], V_k(Z)=Σ_{|S|=k} V(S), this is the stronger normalized Newton version of the source's geometric formulation:
\[
[V_k(Z)/\binom{m}{k}]^2\ge[V_{k-1}(Z)/\binom{m}{k-1}][V_{k+1}(Z)/\binom{m}{k+1}].
\]
It is not merely the usual Alexandrov–Fenchel inequalities with ambient ball factors, and applies to arbitrary generating-vector counts. The argument is independent of the entropy method above, which remains necessary for the full Maclaurin range p>2.

Both independent adversarial audits passed; no native Lean verification is claimed.
