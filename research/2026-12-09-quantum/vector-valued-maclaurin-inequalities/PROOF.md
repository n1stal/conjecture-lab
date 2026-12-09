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