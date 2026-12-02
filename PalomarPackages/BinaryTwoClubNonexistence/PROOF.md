# Nonexistence of binary 2-clubs of maximal rank n≥6
## Target and source
Limbupasiriporn's conjecture on translation KM-arcs of type 4 is equivalent to nonexistence of 2-clubs of rank n in PG(1,2^n) for n>4 (De Boeck–Van de Voorde 2016, arXiv:1512.04818); n=5 was previously solved by computer, then all q for width5 in De Boeck–Van de Voorde FFA82 (2022), arXiv:2006.04961v4. Finite Geometry lecture notes, Problem 5.0.7 (https://euclides.ugent.be/fgaf/resources2019/notes/FGaF-complete-lecture-notes.pdf#page=215) explicitly asks remaining binary n>5. Exact searches on Dec2 including 2026 regular fat linear sets, 2024 clubs classification, translation KM-arcs type4 and Dickson determinant found no full resolution; prior papers still state only small cases or alternative elation arcs (not translation).

## 1. Graph normal form
Let K=F_{2^n}. A 2-club U is an n-dimensional F2-subspace of K² such that exactly one K-line meets U in dimension2, all others meet in dimension≤1. Total occupied projective lines = (2^n−1−3)+1=2^n−3, strictly less than 2^n+1 total. Choose missing K-line, map it to vertical by K-linear isomorphism; projection onto first coordinate is then injective on U, hence bijective by dimension. U becomes graph of F2-linear f:K→K. Slope map s(x)=f(x)/x (x≠0) has exactly one value w with fiber cardinal3, all other occupied fibers cardinal1. There are exactly3 missing finite values (because K has 2^n values and image cardinal2^n−3). Translate all slopes by their missing-value sum via replacing f by f + a·id. Missing values now have sum0. Denote them u,v,u+v; they are pairwise distinct; zero is not among them (if one missing0, other two equal). Collision w remains distinct from missing values.

## 2. Moore determinant and principal minors
Let b_0,...,b_{n−1} be an F2-basis of K. Let M=[b_j^{2^i}]_{i,j}, M_f=[f(b_j)^{2^i}], A=M_f M^{-1}. Moore determinant identity over characteristic2: for indeterminates z_j, det[z_j^{2^i}]=∏_{0≠ε∈F2^n} Σ ε_j z_j. Both sides homogeneous degree2^n−1; each distinct nonzero binary linear form divides determinant because its vanishing gives column dependency, and leading monomial has coefficient1. Thus M invertible, and applying formula over K[t] to z_j=f(b_j)+t b_j gives
D(t):=det(diag(t^{2^i})+A)=∏_{x∈K^×}(t+s(x)).
Indeed matrix before dividing by M is M_f+diag(t^{2^i})M, and det M=∏_{x≠0}x. No assumption on representation of f by q-polynomial needed. Frobenius entrywise squaring on both M and M_f cyclically permutes rows (x^{2^n}=x), so A squared entrywise is conjugate by same cyclic permutation, yielding A_{i+1,i+1}=A_{ii}².
Expanding determinant choosing either diagonal monomial or A entry gives coefficient of t^{N−1−s}, N=2^n, s=Σ_{i∈S}2^i, exactly det A[S,S]. Binary exponents distinct, sign plus in char2.
From slopes:
(t³+d t+e) D(t)=(t^N+t)(t²+w²), where d=u²+uv+v², e=uv(u+v)≠0.
Compare coefficient t^{N+1}: c_1=0; thus A_{00}=0. Then A_{11}=0 by Frobenius. Coefficient t^N gives c_2+d=w², so w²=d. (c_s indexed as above.)
Put Q(t)=∑_{r∈{u,v,u+v}} (t^N+t)/(t+r). Each is polynomial since r∈K; multiplying Q by t³+d t+e sums products of other two linear factors, giving derivative t²+d times t^N+t (since char2). Thus Q=D by cancellation. For each r, (t^N+t)/(t+r)=∑_{j=0}^{N−1} r^j t^{N−1−j} + 1. Indeed, multiply sum = t^N+r^N=t^N+r, extra t+r gives t^N+t, so +1. Therefore c_s=∑_r r^s for 0≤s≤N−2 and c_{N−1}=∑r r^{N−1}+1. In particular for any proper S, det A[S,S]=u^{s}+v^{s}+(u+v)^{s}.
For n≥6 take 5 distinct indices I proper. Let A0=A[I,I], indexed i=1,...,5 (binary exponents from original indices). Then all principal minors of A0 equal ∑_r ∏_{i∈S} r^{2^i}. Hence exact identity of multiaffine determinant polynomial in five variables:
P(z)=det(diag(z)+A0)=∑_{r∈{u,v,u+v}}∏_{i∈I}(z_i+r^{2^i}).

## 3. Rayleigh identity and 3×3×3 grid contradiction
For distinct i,j∈I, determinant identity (Desnanot–Jacobi / Dodgson)
Δ_ij P := (∂iP)(∂jP)−P∂ijP = cof_ij P · cof_ji P.
Each cofactor is affine in each of the three remaining variables and independent of z_i,z_j. Identity applies over any field, can prove through adjugate identity for generic invertible matrix or direct finite determinant expansion (5×5).
For product-sum expression P, expanding Δ in char2 cancels same-r terms and groups three unordered distinct r,s:
Δ_ij P = ∑_{r<s}(r^{2^i}+s^{2^i})(r^{2^j}+s^{2^j}) ∏_{k≠i,j}(z_k+r^{2^k})(z_k+s^{2^k}).
Each coefficient nonzero since r≠s and Frobenius injective. For each of three remaining k set z_k to t^{2^k} for t∈{u,v,u+v}. Then term for r,s nonzero iff every k chose third value t (complement of pair). Thus Δ is nonzero exactly at 3 diagonal label triples (a,a,a), and zero at all 24 mixed triples.

Contradiction: Let X,Y be evaluations of two multiaffine cofactors on this 3×3×3 grid. Along each coordinate the three labels are distinct scalars, so third eval is fixed nonzero linear combination of first two; any two zeros on axis imply all zero. At fixed third label c, each slice is a bilinear evaluation array on 3×3 and pointwise product nonzero only at (c,c). Such arrays have both rank1 (rank of 2×2 evaluation submatrix on first two distinct labels):
- If rank2, no row or col identically zero; each row has ≥2 nonzeros, so support≥6. If both rank2, supports intersect in ≥3 cells, contradiction.
- Thus one rank1. Nonzero (at center), factors into row-vector times col-vector. Each vector nonzero at ≥2 labels. Pick row other than c with nonzero first vector; two columns then give product zeros, forcing other array's row identically zero. This rules out rank2 for other. Both rank1.
- Each slice X_c has a zero row and col. Along center column c, X,Y are nonzero at c and product zero at two other entries; each nonzero linear eval vector has ≤1 zero, hence exactly1. Rank1 makes that zero entry whole row. Likewise center row.
Now X_2=αX_0+βX_1 with αβ≠0 by interpolation in third variable. All three nonzero rank1 2×2 matrices; write X_0=a b^T and X_1=d e^T, with nonzero vectors. det(α a b^T+β d e^T)=αβ det[a d] det[b e]=0. Hence a,d proportional or b,e proportional. Therefore X_0,X_1 share a zero row or column on 3-label grid (as each has one and factors proportional). Their linear combination X_2 shares it too. If zero row label c, then X_c(c,c)=0, contrary product nonzero there. Same for col. This contradiction proves no binary 2-club rank n≥6. n=5 prior proof credited; source's remaining question n>5 fully resolved.

## Status
Complete mathematical argument verified in Lean 4.36.0 using only standard axioms. Independent source-only replay and standalone canonical Challenge comparison pass. No new claim to n=5 prior. Do not infer matrix-code nonexistence for broad AU (§7(c)) from scalar-only obstruction.
