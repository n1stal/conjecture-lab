# The Tutte 12-cage has no quantum symmetry

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

Complete affirmative quantum-rigidity answer (negative to existence of quantum symmetry) to Simon Schmidt's explicit 2020 open question. Exact finite graph certificate plus elementary C*-algebraic proof; no numerical search.

## 1. Exact original scope and prior art

Simon Schmidt, *On the quantum symmetry of distance-transitive graphs*, Advances in Mathematics 368 (2020), 107150, DOI https://doi.org/10.1016/j.aim.2020.107150 , arXiv:1906.06537v1 https://arxiv.org/pdf/1906.06537 . Printed p5, lines237–242 and p39 Remark5.6 lines2356–2357 explicitly leave the Tutte 12-cage's quantum symmetry unanswered (it is the only cubic distance-regular graph not distance-transitive). Definition2.16 p8 is Banica's quantum automorphism group given by a magic unitary U of projections commuting with ordinary adjacency A, without assuming edge-entry commutation; Definition2.18 says no quantum symmetry exactly when the universal C*-algebra is commutative. The same literal question is explicitly named in Schmidt's 2020 dissertation §8.1 and Moritz Weber, *Quantum Permutation Matrices* (2023), DOI https://doi.org/10.1007/s11785-023-01335-x , p14.

We prove that every such U over any unital C*-algebra has pairwise commuting entries. Hence the universal quantum automorphism group is the ordinary automorphism group (known G₂(2) of order 12,096), exactly the original question. No assumption about the target C*-algebra, faithfulness, finiteness, edge commutation, or preservation of bipartition is used.

Expanded exact phrase searches for Tutte 12-cage quantum symmetries, Schmidt Remark5.6, Weber Problem3.8, plus Conjectures.io, Palomar, TrureTuring, LTS and recent 2026 arXiv, found no exact solution. The notable recent AxiomMath spectral determination of the Tutte cage (December 2026) is entirely different: it concerns graphs sharing the same adjacency characteristic polynomial, using Cohen–Tits uniqueness. Quantum rigidity does not follow from being determined by spectrum; do not conflate. Priority remains provisional, independently check December LAIF catalogue before public claim.

## 2. Exact graph, finite integer certificate

Let X be the graph on residues 0,…,125, with neighbors of i equal to i−1,i+1,i+L[i mod18] modulo126, where
    L=[17,27,−13,−59,−35,35,−11,13,−53,53,−27,21,57,11,−21,−57,59,−17].
This is the standard LCF notation for Tutte's 12-cage, also in the open SageMath implementation Tutte12Cage (https://doc.sagemath.org/html/en/reference/graphs/sage/graphs/generators/smallgraphs.html , source https://sources.debian.org/src/sagemath/10.10-3/src/sage/graphs/generators/smallgraphs.py). We independently certify it without trusting a graph name: the 126-vertex graph is simple symmetric cubic and bipartite with parts even vertices E and odd vertices O. For every root, distance layers have sizes (1,3,6,12,24,48,32); every vertex at distance1,…,5 has exactly one preceding-layer neighbor, and every vertex at distance6 has three. It follows that diameter6 and girth12: a shortest even cycle of length below12 would have an opposite vertex reached by two shortest paths of length at most5 (if there were a shorter route it would create a shorter cycle), contradicting unique predecessors. Two distinct shortest length6 routes exist to any last-layer vertex, giving a cycle of length12.

Thus this is the incidence graph of a generalized hexagon of order (2,2), because it is a bipartite graph of diameter6, girth12, with each vertex of degree3. The exact classification by Arjeh M. Cohen and Jacques Tits, *On Generalized Hexagons and a Near Octagon whose Lines have Three Points*, European J. Combinatorics 6(1) (1985), 13–27, primary https://ir.cwi.nl/pub/1827/1827D.pdf (also publisher https://www.sciencedirect.com/science/article/pii/S0195669885800172), proves uniqueness of that geometry up to taking its dual, which gives the same uncolored incidence graph. So X is precisely the cage in the original question. Equivalently it meets the cubic girth12 Moore bound 126.

The standalone checker [verify.js](verify.js) (52 lines, standard JS, no libraries) computes the exact adjacency and BFS distances over all126 roots, checks the above graph properties, then verifies two further finite properties used below. It has been run in an isolated V8 evaluator and returned:
    vertices 126, regularDegree 3, girth 12, diameter 6,
    rootedK4Even 640, rootedK4Odd 608, allRootsChecked 126,
    xorRows 64, xorPairs 4096.
Everything is small integer loops and 64-bit BigInt XOR, no floating-point approximation, graph isomorphism search, or use of an unproved algebraic simplifier. All loops and input are included in the checker; two independent exact reimplementations agreed.

Define R the 0/1 distance-six adjacency matrix of X: R_{xy}=1 iff d_X(x,y)=6. It is a disjoint union of two 32-regular graphs on E and O. The two exact properties:
(a) The number of unordered K4 cliques of R containing a fixed vertex is 640 if that vertex is even, 608 if odd.
(b) On E, adjoin a formal extra vertex 0_G (not the original vertex 0) with all-zero R row and column. Encode each row of this augmented 64×64 matrix as a binary vector. All 64 rows are distinct, and the set of rows is closed under coordinatewise XOR. The checker verifies all 4096 row pairs.

## 3. Proving the two sides of the cage invariant, not assuming it

Let U=(u_{xy}) be any magic unitary commuting with A, over any unital C*-algebra R_alg. Each u_{xy} is a selfadjoint projection, every row/column sums to 1 and has orthogonal entries. The standard distance-preservation relation is
    u_{ij}u_{kl}=0 if d(i,k)≠d(j,l).
Here is the direct proof. Adjacency mismatch yields zero by magic and AU=UA. If one distance is shorter, select a shortest path on its side and insert row sums (or column sums) between the two factors corresponding to its internal vertices. Every term has an adjacency mismatch on a consecutive pair because the other side has no path that short. The equal-vertex case is row/column orthogonality. Consequently U commutes with each distance matrix, including R: the distance relation gives equality U R=R U by expanding each side with row/column sums and discarding mismatching terms. For example, for any i,j,
\[
 (UR)_{ij}=\sum_{l:d(l,j)=6}u_{il}
 =\sum_{l:d(l,j)=6}\sum_k u_{il}u_{kj}
 =\sum_{k:d(i,k)=6}\sum_l u_{il}u_{kj}=(RU)_{ij}.
\]

We next exhibit the rooted K4 count vector as an invariant of U by a planar construction, to avoid any illegitimate reordering of projection products.

Use standard basis e_x of C^{126}. Regard U as its orthogonal matrix corepresentation, so for each m the ordered tensor product U^{⊗m} is unitary (product of the m leg matrices). The constant vector \(\eta=\sum_x e_x\) is invariant. The copy maps \(\Delta_r:e_x\mapsto e_x^{\otimes r}\) are intertwiners for all r≥1, by orthogonality of projections in each column. Thus the equality tensors \(\sum_x e_x^{\otimes r}\) are invariant. The cup and cap from the usual real Euclidean metric are intertwiners (orthogonality of U). Also R is an intertwiner. Hence the edge cap \(\mathrm{cap}_R:e_x\otimes e_y\mapsto R_{xy}\) is an intertwiner, as composition of R on one leg with the metric cap. Tensoring and composition preserve intertwining, without commuting entries.

An invariant vector with m legs may be cyclically rotated: cap its first leg against an input to obtain an intertwiner \(M:V\to V^{\otimes(m−1)}\); apply \(M\otimes I\) to the invariant cup to get exactly the vector with former first leg at the end. No ordinary flip is used.

Here is a fully explicit planar contraction for K4. Start with the invariant central-three-copy tensor \(\sum_d e_d\otimes e_d\otimes e_d\). Apply R to each leg, then apply the copy maps \(\Delta_3,\Delta_2,\Delta_2\) to the three outputs. The first block is ordered left/root/right, the others left/right. This yields the invariant tensor
\[
 \sum_{d,a,b,c}R_{a d}R_{b d}R_{c d}\,
 e_a\otimes e_a\otimes e_a\otimes e_b\otimes e_b\otimes e_c\otimes e_c .
\]
Contract adjacent right_a,left_b with \(\mathrm{cap}_R\), then adjacent right_b,left_c. The remaining order is left_a,root_a,right_c. Cyclically rotate left_a to the end, then contract right_c,left_a with \(\mathrm{cap}_R\). The resulting invariant vector is
\[
 v=\sum_a \left(\sum_{b,c,d}R_{ad}R_{bd}R_{cd}R_{ab}R_{bc}R_{ca}\right)e_a .
\]
Since R is loopless, every surviving tuple has four distinct vertices, forming K4. Thus v_a=6 times the unordered rooted K4 count. The exact certificate gives v_a=3840 on E and v_a=3648 on O. From Uv=v, left multiplication of row x by u_{xy} gives
    (v_y−v_x)u_{xy}=0.
If x,y have different parity the coefficient is nonzero. Therefore U is block diagonal with magic blocks P indexed by E and Q indexed by O. This argument works even if the two graph parts were potentially quantum-isomorphic; no classical automorphism orbit information was needed.

## 4. The even block is classical by its hidden character table

Extend P by one fixed formal zero_G to a magic unitary \(\widetilde P\) on the 64-element set G=E∪{0_G}. Augment the opposition matrix R_E by zero row and column to a binary symmetric matrix B. By property (b), the map \(x\mapsto B_{x,\cdot}\) is bijective onto a binary vector subspace of size64: the zero row is 0_G, rows are distinct and XOR-closed. Pull back XOR to define an elementary abelian additive group structure on G, with identity 0_G and x+x=0_G for all x. Define H_{xy}=(-1)^{B_{xy}}. XOR row addition implies H_{x+y,z}=H_{xz}H_{yz}; symmetry implies H_{z,x+y}=H_{zx}H_{zy}. Thus for every y, the function \(\chi_y(x)=H_{xy}\) is a group character, and the 64 distinct columns (distinct by symmetry of the rows) form the full orthogonal character basis of C(G). Indeed different columns have nontrivial character quotient; the sum of this quotient is zero by translating by an element where it equals −1. There are exactly |G| characters here, so they form a basis. No external symplectic geometry or identification of the group with F₂⁶ is required.

Since P commutes with R_E, the extension commutes B and all-ones J, hence it commutes H=J−2B. Let \(p_{xy}\) denote its entries. The magic unitary induces a unital *-homomorphism \(\alpha:C(G)\to C(G)\otimes R_{\mathrm{alg}}\) by
\[
 \alpha(f)(x)=\sum_y f(y)p_{xy}.
\]
Commutation with H gives
\[
 \alpha(\chi_a)=\sum_x\chi_x\otimes p_{x,a}.
\]
Using \(\chi_a\chi_b=\chi_{a+b}\), multiplicativity and character-basis uniqueness yield the exact ordered identities
\[
 \sum_{x+y=c}p_{x,a}p_{y,b}=p_{c,a+b}\quad(a,b,c\in G).
\]

Take arbitrary entries p=p_{x,a}, q=p_{y,b}, r=p_{x+y,a+b}. Multiply the above coefficient identity on the left by p and use column orthogonality to isolate its unique x summand:
    pr=pq.
Use the identity in the opposite order (b,a) and multiply by q:
    qr=qp.
Taking adjoints of the first gives rp=qp, and of the second gives rq=pq. The third coefficient identity using (a+b,b), with output x (because addition is of exponent two), multiplied on the left by r gives
    rp=rq.
Therefore qp=rp=rq=pq. This proves every pair of entries in the augmented P block commutes (including repeated/zero indices), in particular all even-block entries commute. The same conclusion follows by combining all three pair identities and their adjoints. No commutation was assumed while deriving the ordered multiplication relations.

## 5. Recover the odd block, hence all generators

Let N be the ordinary 0/1 incidence matrix from E to O. The original adjacency of X is \(\begin{pmatrix}0&N\\N^T&0\end{pmatrix}\). The commuting block equation implies
    Q N^T = N^T P.
Fix a source odd vertex s and target odd vertex t. Let the three distinct even neighbors of t be x₁,x₂,x₃. For each such x,
\[
 \sum_{l\in O:\,l\sim x}Q_{s,l}
 =\sum_{y\in E:\,y\sim s}P_{y,x}.
\]
Multiply these three identities for x₁,x₂,x₃ in that order. On the left all factors are sums of mutually orthogonal projections from the same row s of Q. Their product is exactly the sum of Q_{s,l} over odd l adjacent to all three x_i. This set consists only of t, since two distinct odd vertices sharing two even neighbors would give a 4-cycle, impossible in the cage. Thus
\[
 Q_{s,t}=\prod_{i=1}^3\left(\sum_{y\sim s} P_{y,x_i}\right).
\]
All these entries belong to the commutative C*-subalgebra generated by P. Cross blocks are zero, so every entry of U commutes with every other. The standard universal magic algebra now reduces to the classical function algebra on Aut(X): joint products of commuting projections give permutation characters, and adjacency relations exclude exactly the nonautomorphisms. Conversely each genuine automorphism evaluates the universal algebra, and the coproduct is the usual composition. Thus Banica's quantum automorphism group is exactly Aut(X).

This resolves the full explicit question, not only a restriction to type-preserving quantum symmetries. Known ordinary automorphism group G₂(2) (order12,096, isomorphic PSU(3,3)⋊C₂) may be cited as classical background but is not needed for the literal rigidity question.

