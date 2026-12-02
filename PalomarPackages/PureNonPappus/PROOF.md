# Purely multilinear representations of the non-Pappus q-matroid

Source: Gianira N. Alfarano and Sebastian Degen, *Representability of q-matroids via rank-metric codes*, arXiv:2605.15780v1 (15 May 2026), Definition 2.13, Definition 5.1, Section 7 questions (a) and (b). The paper states that no example of a purely multilinear q-matroid was then known. Our construction converts ordinary two-multilinear representations of the non-Pappus matroid into matrix rank-metric representations of its q-analogue. It works over every finite base field, including characteristic two, by the characteristic-independent ordinary block construction in Section 3 below. No claims about question (c) or the smallest possible width.

## 1. The exact original rank function

Let F be a finite field. The ground space is F^9. Let H be the following eight 3-subsets of coordinates (one-based):
    123, 168, 157, 247, 269, 348, 359, 456.
For S a coordinate set, write E_S for the span of its coordinate axes. The source q-matroid rank is rho(U)=min(3,dim_F U) except that rho(E_H)=2 for H in the list. This is a q-matroid: each distinct exceptional pair meets in dimension at most one, and all rank inequalities follow from the dimension formula. In particular, monotonicity and submodularity also hold when a rank-two exceptional 3-space is included. The formal model proves these axioms directly.

Its restriction to coordinate subspaces is the ordinary non-Pappus rank r(S)=min(3,|S|) except for the eight exceptional triples. This ordinary matroid is not representable over any field: the two original triples are collinear, and the other six collinear triples designate the three intersection points in Pappus's theorem. The intersection triple 789 must then be collinear, but source rank says it is independent. Lean proves the Pappus identity by an explicit chart normalization and determinant equations. A purported extension-field representation of rho would restrict to an ordinary matrix representation of r, and its overall rank is three, so compressing the column span to dimension three gives the contradiction. Thus no scalar representation over any extension exists, not merely the extension of the same degree as the code width.

## 2. A key simultaneous coordinate-pivot lemma

Fix any subspace U of F^9 and write Y for a matrix whose columns span U (padding with zeros to a 9x9 matrix if necessary). Put k=rho(U). There is a coordinate subset S of size k for which the selected rows Y_S are independent and the ordinary non-Pappus rank r(S)=k.

Indeed, k<=rank Y, so select k independent rows. For k<3 their coordinate set is not exceptional. For k=3, if the chosen set S is exceptional, there must be a coordinate outside S whose row is nonzero: otherwise U is contained in E_S and has dimension >=3, so U=E_S contradicts k=3. Pick such an outside row. If it lies outside the span of the chosen rows, replace any of them; otherwise its unique expansion in the chosen basis has a nonzero coefficient, and replace the row at that coefficient. Either choice leaves three independent rows. The new triple shares two coordinates with the old one and is distinct. Since no two exceptional triples share two coordinates, the new one is good. This gives the desired set for every U, without enumerating the enormous lattice of subspaces.

## 3. Characteristic-independent ordinary block realization


The Alfarano–Degen source asks whether the non-Pappus q-matroid is purely multilinear (§7(b), arXiv:2605.15780v1). To avoid a characteristic restriction, the ordinary non-Pappus matroid is represented by 2-dimensional block spaces over a finite extension of every finite ground field.

Let x be an indeterminate. Set A=diag(x,x²), B=[[0,x],[x,0]], P=(x−1)(x²−1), Q=x³. Let I be the 2×2 identity matrix and O zero. The nine 6×2 block columns, written as stacks of three 2×2 blocks, are

1. (O,I,O)
2. (I,I,O)
3. (A,I,O)
4. (O,O,I)
5. (I,O,I)
6. (B,O,I)
7. (I,I,I)
8. (QB,adj(A)B,QI)
9. (adj(A−I)(B−I)+PB,adj(A−I)(B−I),PI).

Over the rational function field, the first three and second three each lie on a projective line in the classical Pappus configuration; the latter three blocks are the corresponding cross intersections (in order 15∩24,16∩34,26∩35). Their formulas clear denominators. The eight rank-four triples are 123,157,168,247,269,348,359,456. The triple 789 is independent because block parameters do not commute; unlike scalar projective Pappus, this is a genuinely multilinear representation.

For rigorous all-characteristic validity we do not assume invertible denominators or rely on heuristic determinant sampling. `gen-np.py` generates explicit integer polynomial certificates for every sorted triple. For each of the 76 other triples, the 6×6 matrix N has an explicit integer-polynomial adjugate certificate H such that HN=D(x)I, where D is an explicit polynomial of degree at most 12 with leading coefficient ±1. For each of the eight specified triples, N factors as a 6×4 matrix times a 4×6 matrix, all polynomial entries (no denominators; the first two blocks suffice). `IntPolyCert.lean` proves that exact integer coefficient-list arithmetic identities are sound under evaluation in every commutative ring. `NPGenericCert` checks each entry identity on finite indices by kernel computation, together with leading coefficients ±1. None of these checks relies on a particular characteristic or external algebra system. Then every D remains nonzero as a polynomial over any field. A point x in its algebraic closure avoiding the finitely many roots lies in a finite generated extension; at that point all 76 good triples have rank six (from HN=D I), and all eight bad triples have rank ≤4 by the indicated factorization. `NPBlockRankGeneral` promotes these actual triple ranks to the exact 2× ordinary rank on every subset of all nine labels. This is the full classical block witness over an extension of every finite field, not a search for one characteristic.

The earlier source gives an ordinary 2-multilinear witness over F3; our all-characteristic symbolic family is a convenient constructive strengthening. The novel q-lift then uses the shared generic block matrix specialization and exact coordinate rank of the non-Pappus q-matroid. See the final package proof for that step.

## 4. Generic diagonal weighting of a classical block representation

Take an ordinary two-multilinear representation by blocks A_i of size 6x2 over a finite extension K of F. Thus for every coordinate set S, the concatenated columns A_S have rank 2r(S). Introduce nine scalar variables t_i. For each U and spanning matrix Y define the 6x18 block matrix
    B_U(t)[a,(j,b)] = sum_i A_i[a,b] t_i Y[i,j].
The entries of Y are interpreted via F -> K. This represents the composition of the weighted block generator and the coordinate restriction, before field restriction.

Using the selected S from Section 2, specialize t_i=1 on S and t_i=0 elsewhere. Then B_U equals A_S times the block row matrix Y_S tensor I_2. The former has column rank 2k and the latter row rank 2k: the two block coordinates are independent copies of the same rank-k row map. Their product has rank 2k. Thus at least one 2k minor of the polynomial matrix B_U is a nonzero polynomial in t.

There are only finitely many U over finite F. Choose one such polynomial for every U and take their product. Its nonzero specialization exists over an algebraic closure; all chosen coordinates generate a finite extension T of K. The same tuple t works simultaneously for every U and gives rank B_U(t)>=2rho(U). This is the finite-field specialization mechanism, not an exhaustive search. Compare the earlier generic diagonal construction for scalar coordinate q-matroids (Fulcher's conjecture, solved by Rozhon and Adrian Zámečník in Project Diderot, July 2026). Here the use of a genuinely two-multilinear ordinary matroid and the q-rank preservation argument are essential.

Every specialization also obeys rank B_U(t)<=2rho(U). It is at most six by row count and at most 2dim U because B_U factors through Y tensor I_2. If U=E_H is exceptional, all rows outside H vanish, so the matrix factors through A_H of rank four instead. Hence equality holds for every U. A further finite extension L/T of degree at least five preserves all ranks.

## 5. The actual source matrix rank-metric code

Put m=2[L:F], so m>=10. Choose an F-linear identification L^2 =~ F^m. For z in L^6 define a 9 x m F-matrix C(z) by taking the i-th row to be the F-coordinate image of the two L entries z^T (t_i A_i). Let C be the F-linear image; this is a matrix rank-metric code.

For a subspace U with spanning columns Y, the subcode C(U^perp) consists exactly of codewords satisfying Y^T C(z)=0. Indeed the columns are orthogonal to every vector in U iff they are orthogonal to the spanning columns of Y. The restriction map on C therefore has kernel C(U^perp). Its image is the F-coordinate image of the L-linear image of B_U(t)^T, since the coordinate chart commutes with multiplying by elements of F and summing. Rank-nullity and restriction of scalars give
    dim_F C - dim_F C(U^perp) = [L:F] rank_L B_U(t)
                            = m rho(U).
This is exactly the rank formula in source Definition 2.13. All subspace ranks, including noncoordinate subspaces, are certified; the code is m-multilinear. The impossibility of scalar representation proved above says it is purely m-multilinear. No oracle or unproved field-size assumption is required; the existence of sufficiently large finite extensions follows from the infinitude of the algebraic closure and finite-dimensionality of adjoining finitely many algebraic elements.

Consequently the answer to both open questions (a) and (b) is yes: for every finite field, the precise non-Pappus q-matroid is purely multilinear for some width m>=9. In fact, a width m>=10 is provided, and scalar representation is impossible at any extension degree. The classical F3 6x18 source witness also independently supplies the construction in characteristic three. The all-characteristic witness below is required for the stronger universal conclusion.

## Effective refinement: a uniform width of 168

The existence argument above can be made uniform in the finite base field. Let its cardinality be $q\ge2$, and choose a finite field extension $K/F$ of degree 84, which has $q^{84}$ elements. We first find a parameter $x\in K$ realizing the ordinary non-Pappus block family from the coefficient certificates. For each ordered strictly increasing nonexceptional triple, the polynomial determinant is nonzero in every characteristic (its leading coefficient is \(\pm1\)), and its coefficient-list length is at most 13. There are at most \(9^3=729\) triples. Their product is nonzero of degree at most \(13\cdot729=9477<q^{84}\), so it does not vanish at some \(x\in K\). The eight exceptional triple rank bounds are exact polynomial identities, so the resulting block arrangement has the required ordinary non-Pappus ranks for every coordinate subset.

Choose one padded \(9\times9\) generator matrix \(Y_U\) over \(F\) for every subspace \(U\le F^9\). Since the range of \(Y_U\) is \(U\), this choice is injective, and the number of subspaces is at most \(q^{81}\). For each \(U\), the indicator specialization used above gives a nonzero minor polynomial of size \(2\rho(U)\le6\) in the nine diagonal variables. Each entry of the block matrix is at most linear in those variables. The determinant expansion therefore bounds the total degree of each chosen minor by its size. Their product is nonzero and has total degree at most \(6q^{81}<q^{84}\), since \(q^3\ge8>6\).

By the Schwartz–Zippel bound over the full finite grid \(K^9\), this product is nonzero at some common specialization \(t\in K^9\). Hence all selected lower-rank inequalities simultaneously hold over this same prescribed field. The upper-rank bounds from the original proof are unaffected. Flattening each two-coordinate \(K\)-block to its \(F\)-coordinates yields a matrix rank-metric code of width \(2[K:F]=168\), with every rank numerator exactly \(168\rho(U)\). The ordinary non-Pappus obstruction already excludes vector extension-field codes, including at degree 168. Consequently the exact non-Pappus q-matroid is purely 168-multilinear over **every** finite field.

The number 168 is a uniform sufficient width, not a claim of optimality. The original source's lower bound \(m\ge9\) remains credited. The new machine-checked modules are `NPDegreeBound` (minor total degrees), `NPGrid` (Schwartz–Zippel specialization), `NPGenericFinite` (ordinary block parameter in a bounded field), `NPEffectiveCode` (subspace count and actual rank specialization), `NPExactExtension` (exact degree finite extension via Mathlib), `NPEffectiveWidth` (actual fixed-width matrix code), and `NPFixedWidthSource` (literal source pure multilinearity). No external numerical optimizer or probabilistic assumption enters the formal proof; the finite-grid nonvanishing proof invokes the stock Mathlib theorem.
