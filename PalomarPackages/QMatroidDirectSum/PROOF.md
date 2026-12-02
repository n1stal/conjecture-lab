# A finite linear signature characterization of representable direct sums of q-matroids

**Target and scope.** Heide Gluesing-Luerssen and Benjamin Jany, *Representability of the Direct Sum of q-Matroids*, Journal of Algebraic Combinatorics 61 (2025), article 51, DOI 10.1007/s10801-025-01438-y; arXiv:2211.11626v2, Open Problem 3.10(a), Section 3. The source asks for a characterization of representability of the direct sum in terms of its two representable summands. We give an exact finite, compositional linear-algebraic criterion. It is not a closed-form criterion involving only numerical ranks of cyclic flats, and does not claim that all representable summands have representable direct sum (the authors disprove that). The same criterion works over a specified extension, providing an exact test relevant to part (b), but we do not advertise a simple universal formula for the least extension degree.

The base field is F=F_q. Let E_1,E_2 be finite-dimensional F-vector spaces with q-matroid rank functions r,s, and write a=r(E_1), b=s(E_2). Ranks of an actual representation into K^a are dimensions over K of spans of the images of original F-subspaces under an F-to-K semilinear map, precisely the matrix definition in the source, Theorem 2.3. The direct sum rank on U≤E_1⊕E_2 is the source's Theorem 2.7, formula (2.4):
  R(U)=min_{X≤U} [dim_F U−dim_F X+r(π_1X)+s(π_2X)].

## 1. Canonical finite linear components

Let K be any field, W finite-dimensional over K, and X⊆W any set (possibly infinite). Call Y⊆W *linearly rich* when, for every finite family ℓ_1,...,ℓ_m of linear forms, if each ℓ_i takes a nonzero value at some point of Y then there is one point of Y where all ℓ_i are nonzero. The empty family ensures Y is nonempty.

**Lemma.** There is a unique inclusion-antichain finite family C(X) of linear subspaces L such that:
1. X⊆⋃_{L∈C(X)} L;
2. span(X∩L)=L for each L;
3. X∩L is linearly rich for each L.

Existence: induct on dim(span X). If X is rich take its span. Otherwise some finite family of forms, each nonzero somewhere on X, has no simultaneous nonzero point. Hence X is covered by the slices X∩ker ℓ_i. Each slice has span of strictly smaller dimension, since the original form takes a nonzero value on X. Recursively cover all slices. Replace each rich piece Y by X∩span(Y), which remains rich: a linear form nonzero on the latter cannot vanish on the generating set Y. Delete component spans contained in another.

Uniqueness: if a rich set Y is covered by finitely many linear subspaces but its span lies in none of them, choose for every subspace a linear form vanishing on it and nonzero somewhere on Y. Simultaneous avoidance contradicts the cover. Thus every rich hull is contained in some member of any other finite linear cover. For two reduced covers, apply this observation in both directions, then use their antichain property to obtain equality.

This is the intrinsic family of maximal linear components. It is defined from one subset only and uses no choices about a second factor.

## 2. Bilinear tests on independent components

Let X⊆W_1, Y⊆W_2 and H_1,...,H_m:W_1×W_2→K be finitely many bilinear forms. There exist x∈X,y∈Y with every H_i(x,y)≠0 if and only if there exist L∈C(X), M∈C(Y) such that no H_i vanishes identically on L×M.

Necessity follows from the covers. In the reverse direction bilinearity and spanning give, for each i, witnesses x_i∈X∩L and y_i∈Y∩M with H_i(x_i,y_i)≠0. By richness of X∩L applied to the forms x↦H_i(x,y_i), there is one x with every H_i(x,y_i)≠0. By richness of Y∩M applied to y↦H_i(x,y), there is one y with every H_i(x,y)≠0. This is simultaneous, not merely separate compatibility.

The right-hand side is a finite test using only linear bases for L,M: H_i is not identically zero iff its rectangular coefficient matrix on two bases is not zero.

## 3. Rank-nullity bounds, bases, and the block form

For a q-matroid rank function, r(B)−r(A)≤dim B−dim A when A≤B; this follows by taking a vector-space complement inside B and applying submodularity and dimension-boundedness. The direct sum formula above itself satisfies the three rank axioms. For monotonicity, given U≤V and a minimizing X≤V, use X∩U as a candidate for U; the projection ranks do not increase and dim U−dim(X∩U)≤dim V−dim X. For submodularity, choose minimizers X≤U,Y≤V and use X+Y and X∩Y as candidates; dimension is modular and projected rank sums are submodular. The bound R(U)≤dim U follows from X=0.

For A≤E_1, B≤E_2, one has R(A⊕B)=r(A)+s(B). The upper bound takes X=A⊕B. For each competing X, its dimension is at most dim π_1X+dim π_2X, and the rank-increment inequalities in each factor give the reverse bound.

Let G_i be any chosen representations of the two factors into K^a,K^b respectively. Their block diagonal map G=(G_1,G_2) always has represented rank at most R: rank_G(X)≤r(π_1X)+s(π_2X), and rank_G(U)≤rank_G(X)+dim U−dim X for X≤U. Minimize.

Conversely every representation T of R normalizes into such a block-diagonal representation. The K-spans of the images T(E_1⊕0) and T(0⊕E_2) have dimensions a,b, and their sum has dimension a+b, so their intersection is zero. Choose coordinates separately on the two summand spans. The map into their direct sum agrees with T up to an injective linear map and hence has exactly the same rank on every subspace; its restrictions represent the two specified factors.

For any q-matroid r, an independent subspace A≤U extends to an independent subspace I≤U of dimension r(U). To see this, maximize dimension of an independent extension I of A. If r(I)<r(U), take a flat closure C of I and x∈U\C. Then r(C+Fx)>r(C), so submodularity applied to C and I+Fx implies r(I+Fx)>r(I); the increment bound gives r(I+Fx)=dim I+1. This contradicts maximality. A flat closure exists by taking an inclusion-maximal rank-preserving extension of I. Consequently matching represented rank on all full bases suffices: any U has an independent subspace A≤U of dimension R(U); extend A to a full independent basis B of dimension a+b. A representing rank attaining full rank on B has rank at least dim A on A by the increment inequality and hence at least R(U) on U. The prior upper bound gives equality everywhere.

## 4. A signature belonging to one summand

Fix a common field extension K/F. For a rank-a summand M on E_1, form the finite-dimensional K-vector space
  W_M = K^{(E_1)^a}.
Its coordinate indices are ordered a-tuples of vectors of E_1; these form a finite set because F is finite. For an actual representation G_1:E_1→K^a define a row-tensor feature
  w_{G_1}(x_1,...,x_a)=∏_{i=1}^a (G_1(x_i))_i.
Include w_{G_1} for every actual representation of M over K. Define the signature of M to be the canonical finite family C(X_M), where X_M is this set of feature vectors. Define the other signature independently with E_2,b.

The row-tensor feature is a redundant version of Plücker coordinate data, chosen to make the exact determinant grouping transparent. It uses the full rank of a factor, not a single distinguished representation.

For each ordered tuple v=(v_1,...,v_{a+b}) of vectors in E_1⊕E_2 whose F-span has direct sum rank a+b, define H_v:W_M1×W_M2→K by the Leibniz determinant formula grouping the first a rows and last b rows:
  H_v(x,y)=Σ_{σ∈S_{a+b}} sgn(σ)
       x(π_1v_{σ(1)},...,π_1v_{σ(a)})
       y(π_2v_{σ(a+1)},...,π_2v_{σ(a+b)}).
This is bilinear and its coefficients depend only on the base-field vectors and the two ranks. For actual features it equals the determinant of the block represented vectors G_1(π_1v_j),G_2(π_2v_j). Its nonvanishing is exactly full represented rank of the F-span of v. All such tuples form a finite family determined from r,s through the literal minimum defining R.

## 5. Exact characterization

**Theorem.** Over a specified common extension K, the direct sum is representable if and only if some pair L∈C(X_M1), M∈C(X_M2) has the property that every H_v in Section 4 is nonzero on L×M.

If representable, normalization gives factor representations and all full basis determinants are nonzero, so the component test holds. If the component test holds, Section 2 chooses simultaneous actual features from the two factors; their corresponding representations have every full-basis determinant nonzero. Section 3 proves exact rank equality on every original subspace.

Finally take K to be a single fixed algebraic closure of F. Every finite field extension embeds in K over F, and entrywise extension preserves matrix ranks. Conversely a representation over K has finitely many entries, each algebraic over F, so all belong to one common finite field extension, where the same ranks hold. This proves the sought criterion for existence over *some* finite extension by using two finite canonical signature lists over one prescribed field.

## 6. How one may calculate the signatures

The abstract finite-hull argument makes no algebraic-geometric hypotheses. For effective computation in an algebraic closure of a finite field, one can describe each individual representation set independently using explicit polynomial equalities and inequations: for each F-subspace choose a basis and impose rank via minors (all larger minors vanish and at least one desired minor is nonzero). There are finitely many subspaces. Encode inequations with auxiliary inverse variables, obtaining finitely many affine algebraic charts. Standard effective ideal decomposition over finite fields / their algebraic closure gives finitely many irreducible components of these charts. The image of each irreducible component under the polynomial row-feature map is rich: any finite list of nonvanishing conditions that is individually nonempty is a list of nonempty Zariski-open sets of an irreducible set, hence has nonempty intersection. Its linear span is computed by the linear relations among feature polynomials modulo the component's vanishing ideal. Removing contained spans yields the unique canonical family above.

This computational interpretation uses standard algebraic-geometry algorithms; it is not a claim of polynomial-time complexity. The formal theorem itself proves the finite signature decomposition and exact characterization without requiring those algorithms as assumptions. Over a specified finite extension the same theorem is literal, and finite enumeration of the individual representation sets computes its signatures. Once existence is established over the algebraic closure, increasing the extension degree and applying the finite-field test gives the least representation degree. What is new is the finite compositional criterion; we do not claim a universal simple expression for the minimum.

## Lean verification map

- LinearCover, LinearComponents, CanonicalComponents: finite rich decomposition, unique intrinsic component signatures, simultaneous test.
- DirectRank, DirectAxioms, DirectUpper, DirectBases: literal source minimum and all rank axioms, coordinate products, upper bound, full basis rank recovery.
- MixedDeterminant: actual determinant Leibniz sum grouped into two row-feature vectors and exact full rank equivalence.
- Normalize: arbitrary represented direct sum splits into block diagonal factor representations.
- DirectCriterion: actual finite tuple family, fixed field iff.
- AlgebraicClosureBridge: both directions finite extension / fixed algebraic closure.
- MatrixFidelity: actual source matrices are equivalent to semilinear maps (recover columns on standard basis).
- Solution: canonical exact fixed field and unrestricted finite-extension characterization.

### Exact individual determinant equations (strengthened final module)

One does not need to posit an oracle for the representation set of a factor.
The finite condition defining equationFeatures is as follows: take all
ordered r(E)-tuples v of base-field vectors, compute their known rank in the
factor, and require det(A(v)) nonzero exactly when that rank is r(E).
These polynomial equality and inequality constraints determine an actual
representation. Indeed, the represented rank is itself a q-rank function;
one target full basis forces its total rank to be r(E). Agreement on all
full bases then gives both rank inequalities, by extending independent
subspaces to full bases in each of the two rank functions. This proves the
literal finite equation model, not an assumed equivalence.

The independent finite signature families in the selected theorem are
quantified together with their defining reduced-cover properties, avoiding
proof-dependent choices in the compared statement. Their existence and
uniqueness are proved above the selected theorem. See FactorEquations,
ExplicitSignature, SourceCover.
