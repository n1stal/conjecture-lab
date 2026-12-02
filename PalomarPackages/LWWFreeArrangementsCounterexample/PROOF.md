# Free arrangements with the same exponents and Jacobian Betti numbers, but different chain characteristic polynomials

## Exact answer

The final determination question of Problem 4.4 in Gary Lazzaro, Max Wakefield and Jason Weiss, [Chain characteristic polynomials of matroids](https://arxiv.org/html/2508.04789v1), asks whether the higher chain characteristic polynomials of a free arrangement are determined by the degrees of its logarithmic derivation generators or by the Betti numbers of its Jacobian ideal.

**Neither determines the higher chain characteristic polynomials.** Two essential rank-four graphic arrangements of seven hyperplanes have the same exponents (1,2,2,2), and the same minimal graded Jacobian ideal resolution
\[
 0\longrightarrow S(-8)^3\longrightarrow S(-6)^4
 \longrightarrow J\longrightarrow0,
\]
but their second chain characteristic evaluations at (-1,-1) are 277 and 269, respectively. We prove the exact source determination question in the negative; this does not exclude a structural formula using the full polynomial expressions of a logarithmic basis rather than only its degrees or the Betti data.

## The two arrangements

Take vertices 0,1,2,3,4, fix x_0=0 and use the polynomial ring S=K[x_1,x_2,x_3,x_4] over any characteristic-zero field. Write d_ij=x_i-x_j. The first (fan) graph is formed by three triangles sharing the edge 01, and the second by the chain of triangles 012,123,234. Their edge factors, oriented from higher to lower index, are

- Fan: d_10, d_20, d_21, d_30, d_31, d_40, d_41.
- Chain: d_10, d_20, d_21, d_31, d_32, d_42, d_43.

In each case the arrangement is essential, since the common vanishing of these linear forms forces every x_i=0. The corresponding represented matroid has rank four.

## Actual freeness and equal exponents

A polynomial derivation is represented by its four coordinate polynomials z_i, with z_0=0, acting as D_z=Σ_i z_i ∂/∂x_i. It is logarithmic exactly when each defining factor d_ij divides z_i-z_j. Denote the Euler column by E=(x_1,x_2,x_3,x_4). For the fan use the three further columns
\[
 (0,x_2d_{21},0,0),\quad
 (0,0,x_3d_{31},0),\quad
 (0,0,0,x_4d_{41}).
\]
For the chain use
\[
 (0,x_2d_{21},x_2d_{31},x_2d_{41}),\quad
 (0,0,d_{31}d_{32},d_{42}d_{31}),\quad
 (0,0,0,d_{42}d_{43}).
\]
Every column satisfies every logarithmic divisibility condition. The only nontrivial subtractions in the chain use d_31−d_21=d_32, d_41−d_21=d_42, and d_42−d_32=d_43.

All columns are triangular with nonzero diagonal, so they are linearly independent. They span the complete module, not only a submodule. For any logarithmic z, the first factor x_1 divides z_1; subtract a suitable multiple of E to kill the first coordinate. The second residual coordinate is divisible by the distinct prime forms d_20 and d_21, hence by their product; subtract a multiple of the second column. The third residual coordinate is similarly divisible by both incident factors leading to earlier vertices, because those earlier coordinates now vanish. The same argument applies at the fourth coordinate. Each subtraction preserves logarithmicity and changes no earlier coordinate. All four residual coordinates vanish, proving spanning.

The facts about linear factors follow from polynomial automorphisms (a variable difference is taken to a variable by translating one variable by another), and distinct unoriented edges give nonassociate prime factors by evaluating on a scalar labeling where exactly one of the two linear forms vanishes. These arguments are mechanized directly. The columns have degrees 1,2,2,2, giving identical homogeneous free-basis degree data.

## Exact Jacobian ideal resolution

Let Q be the product of the seven defining factors. Put J=(∂Q/∂x_1,...,∂Q/∂x_4), with all generators homogeneous of degree six. Euler's formula shows Q∈J, so the convention also including Q itself produces the same ideal.

The map S^4→J defined by z↦D_z Q is surjective by the definition of J. If D_z Q=0, then z is logarithmic: for each prime factor p write Q=pR with p not dividing R. The product rule gives D_z(p)R+pD_z(R)=0; hence p divides D_z(p)R and therefore D_z(p). More generally the same argument gives the exact equivalence of factorwise logarithmicity and Q dividing D_z Q.

Write the homogeneous logarithmic basis as E,B_1,B_2,B_3. Since every B_i is logarithmic, D_{B_i}Q=ℓ_i Q, with ℓ_i homogeneous linear. This follows from the product rule: each factor derivative divided by that factor is linear, and ℓ_i is the sum over factors. The proof includes explicit factor quotients for both arrangements. Euler gives D_E Q=7Q.

Thus the three quadratic columns
\[
 T_i=B_i-(\ell_i/7)E
\]
annihilate Q. They are linearly independent, by independence of E,B_1,B_2,B_3. Every z in the kernel is logarithmic and therefore has a unique expression aE+Σ_i b_i B_i. Its derivative of Q is (7a+Σ_i b_iℓ_i)Q, so Q nonzero forces a=−Σ_i b_iℓ_i/7. Thus z=Σ_i b_i T_i. This proves exactness of the resolution and homogeneity of coefficient degree two for every relation-basis entry. All relations have zero constant coefficient in every coordinate, proving the gradient generators are minimal, and the relation-map entries are homogeneous of positive degree. This is the minimal graded free resolution displayed above. Consequently both arrangements have exactly the same graded Betti numbers of J: β_{0,6}=4 and β_{1,8}=3, all others zero. The quotient S/J also has identical Betti numbers.

## Distinct second chain characteristic evaluations

The source already establishes the k=2 diagonal evaluation as the total real face count. For independence, we use the elementary signed face partition proof mechanized in the accompanying support modules (the same proof as the separate face-tower result). A face is the realized sign vector of all seven actual linear forms.

For the fan, first choose the sign of x_1 relative to x_0. If equal, each of the other three vertices has three possible sign positions relative to the common value (below, equal, above). If unequal, each has five possible positions (below both, equal to the lower, strictly between, equal to the upper, above both). These choices are independent and all realizable. Hence the total is 3³+2·5³=277.

For the chain, add vertices 2,3,4 in sequence, each attached to its two parents. For the parent edge at a stage, let (a,b) be the counts of earlier sign profiles with equal or unequal parent values. Adding the new vertex makes the next distinguished edge from one parent to the new vertex. In either case there is exactly one position where this new edge has equal values; there are two other positions if the old parent values agree, four otherwise. Thus the next pair of counts is (a+b,2a+4b). Starting at (1,2) for edge 01 gives
(3,10), (13,46), (59,210). Hence the total is 269.

The Lean proof checks these actual face counts through a complete finite certificate rather than relying on this manual recurrence. Any real labeling of five vertices can be replaced by the ranks of its values (the number of vertices with strictly smaller values); a rank is in {0,...,4}, and all order/equality comparisons are preserved. Conversely any labeling by these ranks is realized by real coordinates after subtracting the root label x_0. Thus all actual faces are exactly the finite images of the 5^5 possible labelings. A base-three encoding of the seven signs is proved injective, and a base-five enumeration of the labelings is proved complete. Fifty blocks, each of 125 labelings, are checked with the Lean kernel using exact decide and exact union equalities. There is no native_decide or externally trusted certificate. Distinct image sizes are 277 and 269.

The actual represented Mathlib matroids are constructed from the arrangement forms, by the linear independence augmentation property. Their rank exponents equal the codimensions of the common zero subspaces by finite-dimensional duality. Thus the selected evaluation is the source's literal nested-subset chain expression, not a graph proxy or assumed face-array count. The unequal evaluations show the polynomials themselves differ. □

## Mechanization

The selected theorem is `LWWFreeClaim.lazzaro_wakefield_weiss_problem_4_4`. It asserts both actual free-basis and Jacobian minimal-resolution predicates, the exact evaluation identification of each defining polynomial with the real linear form, and the two actual rank-four represented finite matroids with second chain evaluations 277 and 269. The algebraic support is generic over any characteristic-zero field; the real arrangement specialization provides the exact unequal values.

- FreePolys, FreeModel, FreeBasis, FreeSpan: prime factors, actual log module, explicit homogeneous basis and full triangular elimination.
- JacobianCore, JacobianBasis, JacobianResolution, JacobianMinimal, LogProductFidelity: actual partial derivatives, exact image and kernel, homogeneous relation basis, minimality, equivalent product conventions.
- FaceModel through RealArrangement: independently derived real arrangement face-count theorem and exact literal chain rank bridge.
- RealGraphModel: actual represented graph matroids, defining linear form evaluation, essentiality, chain evaluation.
- FaceEnumeration, FaceCode, FaceBlock: exact completeness of finite profiles, injective code, complete enumeration and block splitting.
- FaceCertFan0…4, FaceCertChain0…4, FaceCertAll: exact finite kernel-checked count certificate. The generator script is included only for reproducibility; its output is not trusted without checking every Lean proof.
- Statement and Solution: canonical proof-independent source statement and full proof.

Only the standard Lean axioms occur: propext, Classical.choice, Quot.sound. No unproved geometric, combinatorial or algebraic premise.
