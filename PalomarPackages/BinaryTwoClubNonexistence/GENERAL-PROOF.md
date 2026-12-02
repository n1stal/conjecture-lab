# A general large-field obstruction for binary clubs

Let k≥2 and n≥2^k+2. There is no n-dimensional F₂-subspace U of K², K=F_{2^n}, having a unique projective point of weight k and all others of weight at most one. Equivalently, every maximal-rank binary k-club has n≤2^k+1. This strengthens the solved Problem 5.0.7 (k=2); the broader Problem 5.0.6 is not claimed completely classified. The following proof is independent of any finite-field case enumeration.

## Graph, slopes, and Moore determinant
Put N=2^n, m=2^k−1. Since there are N+1 K-lines but only N vectors in U, at least one projective point does not meet U nontrivially. Move that line to the vertical line by a K-linear isomorphism; the projection U→K is an F₂-linear bijection. Thus U is the graph of an F₂-linear f:K→K. The slopes f(x)/x, x≠0, have one fiber of size m (at w), and all other fibers have size ≤1. Hence precisely m field values are missing; let S be that set. Define

- D(T)=∏_{x≠0}(T+f(x)/x),
- F(T)=∏_{r∈S}(T+r),
- H(T)=(T+w)^(m−1).

Counting factors gives DF=(T^N+T)H.

Given an F₂-basis b_j of K, let M_{ij}=b_j^{2^i}, M_f=(f(b_j)^{2^i}), A=M_f M⁻¹. The elementary Moore determinant product identity implies D(T)=det(diag(T^{2^i})+A). Its degree is N−1, and for each subset I of {0,...,n−1}, the coefficient of T^{N−1−s}, s=Σ_{i∈I}2^i, equals the principal minor det A[I,I]. The row-Frobenius covariance is A^(2)=PAP⁻¹ entrywise, where P is the cyclic shift of coordinates. Thus if c_s=[T^s]D.reverse, for every 2s<N−1 we have c_{2s}=c_s²: write s in binary, use the corresponding I (which cannot contain n−1), and shift that set by one without wraparound.

## Exact derivative identity
Let F*=F.reverse, C=D.reverse, H*=H.reverse, where reversal uses natural degree. Reversing DF identity and comparing degrees less than N−1 gives C F* ≡ H* mod T^(N−1). The degree of F* is at most the odd integer m=2e+1, e=(m−1)/2; H* is an even polynomial (a square). Write F* = Σ f_j T^j and H*=Σ a_j T^j. Since H* has only even powers, C F*² ≡ H*F*. For 2s<N−1, the coefficient on the left is Σ_j f_j² c_{2(s−j)} = (Σ_j f_j c_{s−j})² = a_s², by Frobenius doubling. On the right it is Σ_j a_{2j} f_{2(s−j)}. But a_s² is also the coefficient of T^{2s} in H*², namely Σ_j a_{2j} a_{2(s−j)}. Because a_0=1, induction forces f_{2s}=a_{2s}. All even coefficients up to m−1 are covered since m+1≤N. Reversing once again and differentiating, the odd-index coefficients of F become the even-index coefficients of F', and the even-index ones vanish in characteristic two. Therefore F'=(T+w)^(m−1).

Now (T^N+T)F'=DF. By derivative product rule, (T^N+T)F' = Σ_{r∈S}(T^N+T)∏_{s∈S\{r}}(T+s). Each r∈K satisfies r^N=r; hence

Q_r(T)=1+Σ_{j=0}^{N−1}r^j T^{N−1−j},  (T+r)Q_r(T)=T^N+T.

Cancelling nonzero F yields D=Σ_{r∈S}Q_r. For every proper I, the exponent N−1−Σ 2^i is positive, so the constant correction in Q_r does not matter. It follows that det A[I,I]=Σ_{r∈S}∏_{i∈I} r^{2^i}.

## Arbitrary-size principal-minor obstruction
Since n≥m+3, choose m+2 indices and let B be that principal submatrix. Every one of B's principal minors satisfies the displayed sum identity (all are proper subsets of the original n indices). Write a_{ri}=r^{2^i}; for each i these values are distinct as r varies. Expansion by diagonal entries gives the identity

P(z)=det(diag(z)+B)=Σ_{r∈S}∏_i(z_i+a_{ri}).

Choose three labels r₁,r₂,r₃ and five free coordinates. Set each of the remaining m−3 diagonal variables equal to a_{ri} using one distinct remaining label r per fixed coordinate. All summands for those remaining labels vanish, exactly. The resulting polynomial in five variables is a sum of three weighted products ∑_{r=1}³ w_r∏_{j=1}⁵(z_j+a_{rj}); moreover each w_r is a product of differences of distinct values and is nonzero.

Apply the Desnanot–Jacobi identity to the first two free variables, keeping the other three free. The Rayleigh difference ∂₁P∂₂P−P∂₁₂P equals a product of two cross-cofactors, each affine in each remaining variable. Using the weighted three-product expression, this Rayleigh difference is the sum over unordered pairs r,s of

w_r w_s (a_{r1}+a_{s1})(a_{r2}+a_{s2}) ∏_{j=3}⁵(z_j+a_{rj})(z_j+a_{sj}).

On the 3×3×3 grid of the three remaining labels in each coordinate, each pair contribution is nonzero exactly at the constant triple of the third label. Thus the cofactor product is nonzero exactly on the grid diagonal. Such a product of two separately affine grid arrays is impossible by the same elementary interpolation obstruction used in the rank-two case: each 3×3 slice has exactly one zero row and one zero column in each factor; an affine combination of two slices with differing zero row and column cannot itself have a zero row, whereas agreement of a zero row or column would force it in the third slice and violate its nonzero diagonal entry. This is the contradiction.

## Scope and priority
The explicit binary 2-club problem is Problem 5.0.7 (printed p.207) in the Ghent finite geometry lecture notes; the theorem above is an additional uniform weight obstruction for all k≥2, not a complete classification of all clubs. Via the classical equivalence in De Boeck–Van de Voorde, arXiv:1512.04818, Theorems 2.1–2.2, it rules out translation KM-arcs of type 2^k whenever field degree n≥2^k+2. This implication is a mathematical corollary from prior work, not a selected Lean theorem. The n=5 binary 2-club nonexistence is credited to earlier work (and a later q-uniform theorem in arXiv:2006.04961v4). Targeted searches Dec2 2026 for binary club weight bounds, translation KM-arcs nonexistence, and r-fat linearized polynomials did not locate this all-weight n≤2^k+1 obstruction; existing r-fat bounds found impose q-degree restrictions or concern low field degrees. No human endorsement or editorial acceptance is claimed.
