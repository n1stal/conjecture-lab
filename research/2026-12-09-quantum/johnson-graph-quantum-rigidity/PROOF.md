# All Johnson graphs: quantum rigidity, including the last open case J(6,3)

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.


## Original scope and result

Simon Schmidt, *On the quantum symmetry of distance-transitive graphs*, Advances in Mathematics 368 (2020), 107150, DOI 10.1016/j.aim.2020.107150, arXiv:1906.06537v1, primary https://arxiv.org/pdf/1906.06537 . Table 2 p4 records J(6,3) on 20 vertices as the sole unresolved distance-regular graph in that range; p5 lines237–241 explicitly asks whether J(6,3), or generally J(n,k) for k≥3, has quantum symmetry. Definition4.10 p20 gives the standard subset graph. Theorem4.13 proves only k=2,n≥5; this proof settles the full general Johnson question, including all trivial/complete-graph exceptions. The same explicit question is also in Schmidt's 2020 dissertation §8.1 (indexed PDF p142, https://d-nb.info/1216104816/34#page=142), and Moritz Weber's *Quantum Permutation Matrices* (2023), p14 (https://universaar.uni-saarland.de/bitstream/20.500.11880/35774/1/s11785-023-01335-x.pdf#page=14), names J(6,3) among outstanding cases.

**Theorem.** For legitimate finite parameters 0≤k≤n, the ordinary Johnson graph J(n,k) has no quantum symmetry whenever 2≤min(k,n−k) and (n,k)≠(4,2). Its quantum automorphism group in Banica's original sense is exactly its classical group: S_n if n≠2k, and S_n×C_2 if n=2k≥6. The singleton cases k=0,n are trivial; the cases min(k,n−k)=1 are K_n, with quantum symmetry exactly when n≥4; J(4,2) has quantum symmetry. Thus every nontrivial original Johnson family parameter k≥3, n≥2k has classical group. In particular J(6,3) is quantum rigid, with classical group of order 1440. The known k=2 and exceptional cases are included for the full classification but not claimed newly discovered.

Expanded exact-title, family and formula queries including 2026 literature found no previous resolution beyond original k=2. Schmidt–Yamashita's 2025 paper concerns polar graphs, not Johnson; Marashdeh arXiv:2609.00462 concerns prime-order circulants, not Johnson; 2026 twisted Johnson paper concerns a different signed graph and classical automorphisms; recent quantum chromatic number work is unrelated. Targeted public indexed Conjectures.io, TrureTuring, EvidencePress, LeftToSolve and Palomar searches yielded no exact solution; LAIF arXiv:2612.01141v1 HTML full text no matches for "Johnson graph" or "quantum automorphism". Scope screening provisional, not exhaustive.

## 1. Actual first harmonic of the Johnson graph

By complementation assume 1≤k≤n/2, and consider the finite set X of k-subsets of [n]. Its unweighted simple adjacency A has neighbors obtained by replacing one selected point by one unselected point. For a j-subset D let F_D(S)=1_{D⊆S}; let W_j be their complex linear span in C(X). W_0 is constants, W_k=C(X), and W_{j−1}⊂W_j because
 F_D = 1/(k−j+1) Σ_{C⊃D, |C|=j} F_C   (|D|=j−1).
For j≥1, count neighbors containing D when |D∩S|=j,j−1,or smaller to obtain
 A F_D = θ_j F_D + (k−j+1) Σ_{i∈D} F_{D\{i}},
 θ_j=(k−j)(n−k−j)−j.
Indeed the count is (k−j)(n−k) if D⊆S, k−j+1 if precisely one element missing, and 0 otherwise. The constant eigenvalue θ_0=k(n−k). As A is symmetric, each W_j∩W_{j−1}^⊥ is an eigenspace for θ_j, and these spaces span the full function space (some could be zero, irrelevant). The numbers θ_j are strictly decreasing for 0≤j≤k since θ_j−θ_{j+1}=n−2j>0. Hence the exact θ_1 eigenspace is W_1∩W_0^⊥.

For 1≤k≤n−1 the n membership functions F_{i} are linearly independent: if Σ c_i F_i(S)=0 for all S, replacing any i with j in an S containing i not j gives c_i=c_j, then k c=0. Let V be the real Euclidean subspace of R^n with Σ_i v_i=0, inner product standard. Put P=I−(1/n)J, the orthogonal projection on V, p_i=P e_i. Set x_S=1_S−(k/n)1∈V, and identify v∈V with function f_v(S)=x_S·v; these span exactly the θ_1 eigenspace. This identification is a constant times a real isometry: the covariance Σ_S x_S x_S^T is S_n-invariant, has constant diagonal and constant offdiagonal, annihilates 1, and is positive definite on V by injectivity, so is a positive scalar times P. Its dimension is n−1. In the middle case n=2k, we may instead use sign vectors x_S=2·1_S−1, a harmless scalar rescaling, and retain the same identification.

## 2. Genuine quantum coaction and planar tensor intertwiners

Let U=(u_{ST}) be any magic unitary with entries in an arbitrary unital C*-algebra satisfying A U=U A, exactly Banica's graph relations. The map α:C(X)→C(X)⊗R defined by α(f)(S)=Σ_T f(T)u_{ST} is a unital *-homomorphism by row orthogonality, and preserves the sum over S by column sums. Since U commutes A it preserves the exact spectral eigenspace identified with V. Use the real isometric identification above (scalar cancels) and a real orthonormal basis of V to denote its induced matrix corepresentation by w. It is orthogonal, w w^T=w^T w=I, with selfadjoint entries: U is real in the sense of selfadjoint generator entries, and compression by the real isometry gives these identities using spectral invariance and the full magic orthogonality. Tensor product corepresentations are the ordered products of entries (unitary matrices, as they are ordered products of unitary leg matrices).

For m=3 or 4, the tensor
 T_m = Σ_{S∈X} x_S^{⊗m} ∈ V^{⊗m}
is an invariant vector. To see this first as a covector, multiplicativity and trace invariance give Σ_S α(f_{v_1})(S)···α(f_{v_m})(S)=Σ_S f_{v_1}(S)···f_{v_m}(S)·1, exactly the ordered tensor intertwining equation for the m-linear form with tensor T_m. Taking adjoints gives the vector invariant because the tensor-product representation is unitary. The real cup g=Σ_j b_j⊗b_j over any orthonormal basis b_j of V is invariant, and its adjoint cap (inner product) is an intertwiner, by orthogonality. Tensor products and composition of intertwiners are allowed without commuting entries. All planar tensor diagrams used below are explicit compositions of these maps. In particular cups in positions (1,2)(3,4), and the nested (1,4)(2,3), give the invariant tensors
 I_1=g_{12}g_{34}, I_2=g_{14}g_{23}.
The third pairing F=g_{13}g_{24} is not initially assumed invariant: it is precisely the crossing we must construct.

For any invariant vector t∈V^{⊗m}, cyclically rotating its tensor positions also gives an invariant vector, without assuming a flip. Explicitly form the map V→V^{⊗(m−1)} by tensoring the identity with t and capping the input with its first leg. Tensor this map with identity and apply to cup g; the resulting invariant vector is the cyclic rotation moving the first leg of t to the end. This elementary rigidity operation will close a planar cycle below.

If F is shown invariant, contract its first two legs against input x⊗y by two nested caps: in the ordered tensor x⊗y⊗F contract y against first F leg, then x against the next. As F=Σ_{i,j} b_i⊗b_j⊗b_i⊗b_j, output is y⊗x. Hence the ordinary flip on V⊗V is an intertwiner. In matrix entries the flip relation forces every pair w_{ij},w_{rs} to commute. Each f_{p_i} is membership minus a constant (or the corresponding sign function); these functions distinguish and generate all of C(X), since each point indicator is a product of the corresponding membership and nonmembership functions. Their α-images have coefficients in the commutative algebra generated by w. Multiplicativity therefore puts every u_{ST}=α(δ_T)(S) in that commutative algebra. Consequently the full magic generators commute, proving actual graph quantum rigidity. This argument holds for arbitrary target C*-algebras, so in particular the universal Banica quotient is classical.

## 3. Invariant tensor dimension and the off-middle case

Classical S_n acts by permuting coordinates of V, and its invariant tensors in V^{⊗3} are spanned by D_3=Σ_i p_i^{⊗3}; in V^{⊗4} they are spanned by D_4=Σ_i p_i^{⊗4} and the three metric pairings I_1,I_2,F. Here is a direct proof without representation theory: a coordinate tensor in (R^n)^{⊗m} invariant under S_n has coefficients constant on equality patterns of indices. Hence it is a linear combination of the tensors demanding equality within each block of a set partition of the m positions (invert the triangular inclusion relation over coarser equality patterns). Project each leg by P; any partition with a singleton block vanishes because Σ p_i=0. For m=3 only the full block remains; for m=4 only full block and 2+2 partitions survive. The latter are exactly metric pairings since Σ_i p_i⊗p_i=g. All T_m are S_n-invariant by permutation of subsets.

Assume now 2≤k≤n−2 and k≠n/2. For v=p_1, x_S·v=1−p if 1∈S and −p otherwise, p=k/n. Thus
 T_3(v,v,v)=|X| p(1−p)(1−2p) ≠0.
Since T_3 is a nonzero scalar times D_3, D_3 is invariant. Contract two copies of D_3 along adjacent legs (external legs grouped first two and last two); their indices give
 Σ_{i,j} (δ_ij−1/n) p_i⊗p_i⊗p_j⊗p_j = D_4−I_1/n.
This is allowed as a planar composition (two D_3 tensors with one cap), so D_4 is invariant.

Symmetry under all permutations of the four tensor positions gives T_4=A_0 D_4+B_0(I_1+I_2+F) for some real A_0,B_0. For completeness these coefficients are unique when n≥4: the three metric pairings are linearly independent on a Euclidean space of dimension ≥2, and D_4 is not their span. To see the latter, D_4 is fully symmetric, so if in their span its three coefficients would agree; evaluate at (v,v,w,w) for v=e_1−e_2,w=e_3−e_4, which are orthogonal with disjoint support, giving D_4(...)=0 but the sum of metric pairings equals 4. Therefore coefficient zero, contradiction D_4≠0. Since T_4 is fully symmetric, its pairing coefficients agree.

For those same disjoint v,w, T_4(v,v,w,w)>0: every summand is nonnegative, and a k-set selecting exactly one element from each of the first two pairs exists because 2≤k≤n−2. Thus B_0=T_4(v,v,w,w)/4>0. Subtract A_0 D_4 and B_0(I_1+I_2) from T_4 to obtain the nonzero scalar B_0 F as invariant. By Section2 quantum rigidity follows for all off-middle parameters, not merely k=2.

## 4. Middle case: normalized fourth moment

Suppose n=2k≥6. Use x_S=2·1_S−1. Let T_4=A_0 D_4+B_0(I_1+I_2+F) as before. At v=e_1−e_2,w=e_3−e_4,
 T_4(v,v,w,w)=16·4 binom(n−4,k−2),
because both pair differences have squared magnitude4 exactly when S picks one of each pair. Therefore B_0=16 binom(n−4,k−2)>0.
At v repeated four times, D_4(v^4)=2, metric-sum value12, and
 T_4(v^4)=16·2 binom(n−2,k−1).
Consequently A_0=16[binom(n−2,k−1)−6 binom(n−4,k−2)], and with k=n/2 the binomial ratio is 4(n−3)/(n−2), so A_0/B_0=−2n/(n−2). The normalized tensor
 T=T_4/B_0=I_1+I_2+F−cD_4,    c=2n/(n−2),
is an invariant vector even though F and D_4 are not individually known to be invariant.

## 5. The planar wheel and exact symbolic crossing certificate

Define W by taking five copies of T: one central four-leg tensor, four outer tensors around a square, one spoke joining each outer to the central, and one square edge joining successive outers cyclically. Each outer has one remaining external leg, in cyclic external order 0,1,2,3. Every internal edge means contracting with the metric on V. This wheel is planar, with no hidden crossing. Explicit composition: start with the central invariant vector T. Form the intertwiner M:V→V^{⊗3} by capping an input against the first leg of T, apply M^{⊗4} to the central vector. Each block of three outputs is ordered LEFT, OUT, RIGHT (numeric T is fully symmetric). Cap each RIGHT against the next LEFT for the first three adjacent pairs. Remaining order is LEFT_0, OUT_0, OUT_1, OUT_2, OUT_3, RIGHT_3. Cyclically rotate LEFT_0 to the end using the operation proved in Section2 and cap the last pair. The result W is an invariant vector and equals precisely the defined network. No permutation of nonadjacent legs or commutation of algebra entries was assumed.

We now give a fully finite symbolic calculation of its crossing coefficient for ALL n, with integer enumeration and polynomial arithmetic, not interpolation or numerical conjecture. Express W in the classical tensor basis:
 W=A_1 I_1+A_2 I_2+A_3 F+A_4 D_4.
Expand each tensor T as its four terms: three pairings, or −c D_4. Thus there are 4^5=1024 choices. For a choice having d vertices of type D_4, replace each pairing vertex by two local metric strands. Every resulting connected strand component is a closed loop (factor n−1), or a path with exactly two endpoints among external legs and D_4 half-edges. An external-to-external path gives the corresponding metric pairing. An external-to-D path gives the external coordinate of p_i at that D_4 index. A D-to-D path contributes ⟨p_i,p_j⟩=δ_ij−1/n, including i=j. Expand each such inner product in exactly its two terms; if δ chosen, identify the corresponding D_4 indices; otherwise record one factor −1/n. Let z be the number of negative terms. Each index equivalence class with no external legs sums to n (write f for their number); a class with one external leg vanishes by Σ p_i=0. A class with two external legs gives g; a class with four gives D_4; a class with three forces a singleton elsewhere since total external legs four, and vanishes. Thus every nonzero expanded term is exactly one of I_1,I_2,F,D_4 times
 (-c)^d (-1/n)^z n^f (n−1)^l,
where l is the count of closed metric loops. This enumerates all terms by distributivity, with multiplicity and sign exact. It uses only the identities Σ p_i=0, Σ p_i⊗p_i=g and ⟨p_i,p_j⟩=δ_ij−1/n, valid for actual V.

The short standalone exact checker is [wheel-checker.js](wheel-checker.js) (131 lines, 5422 bytes, no libraries). It enumerates 1024 local terms and 4838 total δ-or-negative expansions, 904 vanish, leaving 686,686,280,2282 contributions respectively for I_1,I_2,F,D_4. It uses disjoint-set bookkeeping of the 24 leg nodes to identify metric paths and loops (each non-D node degree2, D and external endpoints degree1). A second disjoint-set pass implements δ identifications. Exact signed polynomial arithmetic uses BigInt. No matrix numerical calculation, interpolation, or search is used. The enumeration is finite independent of n; it proves a symbolic all-n identity.

For transparent hand audit, these are the two relevant count tables: each row (d,z,f,l; multiplicity). Rows omitted have count zero.
 F:
 (0,0,0,0;54), (0,0,0,1;13),
 (1,0,0,0;44), (1,1,0,0;44),
 (2,0,0,0;6), (2,1,0,0;18), (2,2,0,0;54),
 (3,2,0,0;14), (3,3,0,0;28), (4,4,0,0;5).
 D_4:
 (1,0,0,0;182), (1,0,0,1;21),
 (2,0,0,0;216), (2,0,0,1;4), (2,1,0,0;364), (2,1,0,1;8),
 (3,0,0,0;86), (3,1,0,0;332), (3,2,0,0;386),
 (3,2,1,0;4), (3,3,1,0;4),
 (4,0,0,0;15), (4,1,0,0;90), (4,2,0,0;215), (4,3,0,0;208),
 (4,4,1,0;8),
 (5,0,0,0;1), (5,1,0,0;8), (5,2,0,0;28), (5,3,0,0;52),
 (5,4,0,0;45), (5,4,1,0;1), (5,5,1,0;4).
Substitute c=2n/(n−2). A row contributes signed multiplicity
 (-1)^(d+z) 2^d n^(d−z+f) (n−1)^l/(n−2)^d.
The exact numerator of A_3 with denominator (n−2)^4 (ascending powers of n) is
 [448,−48,−528,432,−127,13],
and A_4 with denominator (n−2)^5 is
 [0,−896,288,944,−848,254,−26].
For completeness the two equal noncrossing A_1=A_2 have denominator (n−2)^5 and numerator
 [−896,160,1424,−1392,534,−80,−1,1].
Eliminate D_4=(I_1+I_2+F−T)/c. The coefficient of F in W after subtracting an explicit linear combination of the known invariant tensors I_1,I_2,T is
 b=A_3+A_4/c
 = (96n−56n²+8n³)/(n−2)^4
 = 8n(n−3)(n−4)/(n−2)^4.
This is strictly positive for every integer n≥6 and zero at n=4 (the genuine known exception). Hence F is invariant and Section2 proves quantum rigidity in all middle cases n=2k≥6.

Independent direct small-instance sanity, not part of the proof: at n=6,k=3, take unnormalized T_4=Σ x_S^⊗4 and G=6P, obtaining raw wheel expression
 W_raw=10,223,616 (G_12 G_34+G_14 G_23)+1,048,576 G_13 G_24+43,712,512 T_4.
For n=6 B_0=32, and the normalized crossing coefficient is 36·1,048,576/32^5=9/8, exactly the above general formula. Four components (0011,0101,0110,0000) computed independently by 6×6 integer trace products: 1,141,112,832; 920,911,872; 1,141,112,832; 1,411,645,440. This independent small check confirms the wheel orientation and normalization.

## 6. Classical group and exceptions

For completeness, when 2≤k≤n/2 the maximal cliques of J(n,k) are exactly the stars containing a fixed (k−1)-set and tops contained in a fixed (k+1)-set. Given adjacent S,T with intersection A and union B, any common neighbor either contains A or lies inside B. A star-only vertex (extra element outside B) and a top-only vertex (omits one element of A) are not adjacent (intersection k−2), so a clique cannot mix the two kinds. Each star/top is maximal and has sizes n−k+1 and k+1. For n>2k, sizes distinguish the families. Star intersection exactly one occurs precisely when their (k−1)-sets are adjacent in J(n,k−1). Hence the graph automorphism descends to J(n,k−1), recursively to K_n, and the induced permutation of fixed (k−1)-sets determines each k-set from those it contains. Thus group S_n. For n=2k, the graph of maximal cliques with adjacency when their intersection has exactly one vertex has two connected components: stars and tops, each J(n,k−1) via complement for tops. Star-top intersections have size 2 if the (k−1)-set lies in the (k+1)-set, else zero. Thus any automorphism preserves types or swaps them; compose in the latter case with global complementation, which commutes with S_n. Then descend as before. Complement is not an element of S_n acting on k-sets for k≥2 (choose a set containing i and its putative image σ(i); it could not map to complement). This proves S_n×C_2. In every rigid case the commuting universal magic algebra equals the classical function algebra: joint products of commuting projections partition into ordinary permutation characters, nonautomorphisms vanish by adjacency relations, every genuine automorphism is an evaluation. Coproduct agrees with group multiplication.

k=0 or n gives one vertex. min(k,n−k)=1 gives K_n; for n≥4 two disjoint 2×2 magic blocks built from noncommuting projections p,q in M_2(C), and fixed remaining vertices, commute with K_n adjacency, showing quantum symmetry. For n≤3 all magic entries commute: for distinct rows a,c and columns b,d, expand u_ab u_cd over row a. If a third column x exists, 0=u_ab u_ax=Σ_y u_ab u_cy u_ax has only y=d potentially nonzero (y=b,x vanish by column orthogonality); hence that term zero, and the same reasoning with row a expansion gives u_ab u_cd=u_ab u_cd u_ab and then equality with its adjoint. J(4,2) is K_{2,2,2}, its three independent pairs the complementary 2-subsets. Apply the same two noncommuting 2×2 magic blocks on two of these independent pairs and identity on third, preserving adjacency (every between-different-pair block is all ones and diagonal blocks zero). This yields quantum symmetry explicitly. Degenerate and known cases not novel.

This settles the full literal Schmidt general Johnson question, not a finite-dimension subcase. No claim about all Kneser graphs (except ones with same distance algebra via separate proof)..

---

## Companion full Kneser classification from the Johnson first-harmonic theorem


Schmidt 2020, *On the quantum symmetry of distance-transitive graphs*, arXiv:1906.06537v1 §4.3 (p20 lines1235–1244), studies both Johnson and Kneser k=2 and asks the natural extension k>2, noting odd graphs as one prior Kneser special case. The specific p5 general question is Johnson; this companion settles the Kneser extension as well, not a separate unrelated claim.

**Theorem:** Every ordinary Kneser graph K(n,k) of k-subsets of [n], with adjacency disjointness, n>2k≥4, has classical quantum automorphism group S_n. For k=1 it is K_n, known classical iff n≤3. For n=2k,k≥2, graph is a matching of complementary pairs, has quantum symmetry. For n<2k (0≤k≤n) it is empty graph on binom(n,k) vertices and has quantum symmetry iff that count≥4. For k=0 the one-vertex convention with no loops trivial. Thus complete classification of quantum symmetry status.

### Proof

For n>2k, use the exact same function spaces W_j spanned by F_D(S)=1_{D⊆S}, |D|=j, as in the full Johnson proof. The Kneser adjacency B satisfies directly
 (B F_D)(S) = binom(n−k−j,k−j) · 1_{D∩S=∅}
             = binom(n−k−j,k−j) Σ_{E⊆D} (−1)^|E| F_E(S).
The first count selects the remaining k−j elements of the neighboring k-set from outside S∪D when D disjoint S. The latter is elementary inclusion-exclusion (product of 1−membership). Therefore each W_j is preserved, and modulo W_{j−1} the eigenvalue is
 ξ_j=(−1)^j binom(n−k−j,k−j).
Since B is symmetric, it acts as ξ_j on W_j∩W_{j−1}^⊥. For 0≤j<k the absolute binomial ratios are (k−j)/(n−k−j)<1, since n>2k. Hence these eigenvalues are all distinct. Exactly the same first harmonic V=W_1∩W_0^⊥ is preserved by every magic unitary commuting with B. In fact all eigenspaces are exactly shared with the Johnson adjacency since the same nested orthogonal decomposition holds with distinct eigenvalues for each. Each adjacency is a real polynomial of the other, by Lagrange polynomial assigning the corresponding eigenvalues on the common spaces (including any zero-dimensional spaces harmlessly). Thus their universal quantum automorphism algebras and ordinary automorphism groups actually coincide.

In particular n>2k,k≥2 lies in the off-middle Johnson proof. Its classical group S_n and quantum rigidity follow immediately. No new wheel argument required. This covers all nontrivial connected Kneser graphs except k=1 complete as above.

If n=2k, two k-subsets disjoint iff complementary, so matching. For k≥2 there are binom(2k,k)/2≥3 pairs. Choose two pairs and independently place noncommuting 2×2 magic blocks on them (entries P,1−P and Q,1−Q for noncommuting projections in M2(C)), identity elsewhere. This commutes with each pair's swap adjacency and all other zero blocks, hence quantum symmetry. If n<2k, any pair of k-sets intersects; graph empty, whose universal magic group is S_N^+ with quantum symmetry iff N≥4 by the explicit small magic proof and two-block witness in the Johnson note. No novelty claimed for degenerate matching/empty/complete cases.

The original k=2 theorem and prior odd graph cases explicitly credited. Expanded search conducted for Johnson and Kneser general quantum rigidity; no exact prior beyond those identified. Priority provisional. Two independent mathematical audits passed.
