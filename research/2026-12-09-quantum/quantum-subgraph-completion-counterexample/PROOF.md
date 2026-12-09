# A quantum subgraph need not extend to a quantum-isomorphic graph

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.
## Full negative answer to Weber's Problem 3.7 (2023)

### Exact original scope and prior art

M. Weber, *Quantum Permutation Matrices*, Complex Analysis and Operator Theory 17, 37 (2023), DOI https://doi.org/10.1007/s11785-023-01335-x. Published primary https://link.springer.com/article/10.1007/s11785-023-01335-x, §3.2 lines 365–373 (PDF p14). The hypothesis is an m×N rectangular array of projections, m≤N, with each row summing to identity, distinct entries in each column orthogonal, and with both adjacency-mismatch annihilation relations (c),(d) of Def. 2.12. (The indexing in the rectangular paragraph is source rows, target columns; the definition is transposed, which does not change these symmetric relations.) Is a completion of the ordinary graph Γ₁ to a graph Γ₁′ quantum isomorphic to Γ₂ necessarily possible? We show no, even without requiring the completion to extend the particular operator array, and even if one permits new edges among the original vertices as well as adding vertices. Our source is a complete graph, so induced-subgraph versus subgraph wording makes no difference.

The underlying quantum clique/independence separation is the standard Mermin–Peres magic-square construction, used in A. Atserias et al., *Quantum and non-signalling graph isomorphisms*, JCTB 136 (2019) 289–328, arXiv:1611.09837, §6 Theorem 6.4 and Figs.1–2. The unmarked consistency graph by itself is NOT a counterexample, since it is quantum isomorphic to the satisfiable all-positive-sign version that contains K₆. The new step is a small actual uncolored marking which preserves the partial rectangular array on that core while ensuring the marked target's entire quantum-isomorphism class is its ordinary isomorphism class. No prior source for this graph-completion counterexample was found by expanded exact P3.7/title/author searches, quantum induced-subgraph/extension and clique/isomorphism searches, public registry indexes (Conjectures.io, Palomar, TrureTuring, LTS, Hexagon), and LAIF arXiv:2612.01141v1 (no “quantum isomorphic” match, Weber match concerns class numbers). Banica's AI-assisted Nov 2026 *Quantum partial permutations in action*, Hexagon 2611.00906v1, studies magic completions of operator corners and partial automorphism algebras, not this graph completion; its text has no “graph completion” match. Priority provisional, not an exhaustive claim.

### 1. Actual 24-vertex consistency core H₀

Let X=[[0,1],[1,0]], Y=[[0,-i],[i,0]], Z=[[1,0],[0,-1]], and I the 2×2 identity. Use the following 3×3 array of selfadjoint involutions on C⁴:
\[
(M_{ij})=
\begin{pmatrix}
X\otimes I&I\otimes X&X\otimes X\\
I\otimes Z&Z\otimes I&Z\otimes Z\\
X\otimes Z&Z\otimes X&Y\otimes Y
\end{pmatrix}.
\]
In each row and column the three matrices commute; the prescribed products are +I₄ for all three rows and the first two columns, and −I₄ for the last column. This follows directly from XZ=−iY, ZX=iY, and each Pauli squaring to identity. Number the six contexts R₁,R₂,R₃,C₁,C₂,C₃ in that order. Let s=(+1,+1,+1,+1,+1,−1). For a row context read variables in column order, and for a column context read variables in row order.

There are four sign assignments x=(x₁,x₂,x₃)∈{−1,+1}³ of product s_c in each context c. Write V₀={(c,x)}. The ordinary simple graph H₀ has an edge between distinct vertices iff their contexts are distinct and their assignments agree on every shared variable. Thus vertices of the same context are nonadjacent, distinct contexts on the same side are completely joined, and opposite-side contexts have an edge exactly when their shared entry agrees. This is the ordinary complement of the inconsistent-assignment 24-vertex magic-square graph.

Every core vertex has degree 2·4+3·2=14, hence H₀ has 168 edges. No clique of size six exists: any such clique must contain one assignment from each context and the agreement conditions then assign a common scalar sign to each of the nine variables. Multiplying all six prescribed products gives −1, but each sign occurs twice, so the result must instead be +1, contradiction.

### 2. A 29-vertex marked target H

List the four allowed sign triples within each context lexicographically, with −1 preceding +1. From the following six rows assign a distinct code k(c,x) to each core vertex in this order:
\[
\begin{pmatrix}
17&19&18&3\\
22&30&23&14\\
5&6&7&15\\
24&28&16&12\\
4&1&21&20\\
10&0&2&8
\end{pmatrix}.
\]
All 24 codes are distinct in {0,…,31}. Add five marker vertices b₀,…,b₄, pairwise nonadjacent. Join b_j to a core vertex iff bit j (least significant bit j=0) of its code is 1. No other edge is added. These are actual ordinary, unweighted, uncolored simple graphs.

The degree and context-support table for b_j is:
\[
\begin{array}{c|c|l}
j & \deg_H(b_j) & \text{contexts containing some neighbor (numbered 1–6)}\\
0&9&1,2,3,5\\
1&12&1,2,3,6\\
2&13&2,3,4,5\\
3&8&2,3,4,6\\
4&11&1,2,4,5
\end{array}
\]
This is obtained by inspecting the five bits of the displayed integer table. In particular the marker degrees are five distinct numbers less than 14; core vertices have degrees at least 14. The graph H has 29 vertices and 168+53=221 edges. It is connected: H₀ is connected since same-side distinct contexts are completely joined and opposite-side contexts have edges; every marker has neighbors in H₀.

There is no K₆ in H. A clique using no marker lies in H₀, already ruled out. A clique may use at most one marker because markers are independent; that marker's neighbors occupy only four contexts, and a clique includes at most one vertex per context. Its size is therefore at most five.

### 3. Actual rectangular magic injection K₆ → H

The source Γ₁ is K₆ on the six contexts. For each context c and allowed assignment x, let
\[
P_{c,x}=\prod_{r=1}^3\frac{I_4+x_r M_{c,r}}2,
\]
where M_{c,r} denotes the r-th Pauli observable in the context. These factors are commuting orthogonal projections (each factor is a spectral projection), so the product is an orthogonal projection. Summing P over all eight sign triples gives I₄ by product expansion. If the sign product is not s_c, then P=0 because the context product equals s_c I₄, whereas its restriction to the joint eigenspace would have the wrong sign. Distinct triples produce orthogonal projections. Thus the four allowed P form a PVM. If contexts c,d share a variable and assignments x,y disagree on it, then P_{c,x}P_{d,y}=0: the first projection can be factored with the corresponding spectral projection immediately on its right, the second with the complementary spectral projection immediately on its left. The reverse product is zero by adjoint. This does not assume measurements of different contexts commute.

Define U as the actual 6×29 array:
\[
U_{c,v}=
\begin{cases}
P_{c,x},&v=(c,x)\in V₀,\\
0,&\text{otherwise (including all marker columns).}
\end{cases}
\]
Each row sums to I₄; each column has at most one nonzero entry, so distinct rows are orthogonal in each column. Every entry is a projection. If the source vertices coincide (no edge) and target vertices are adjacent, entries in the same row at distinct columns are orthogonal. If the source vertices differ (an edge) and targets are nonadjacent, either some entry is zero, or they are distinct core contexts with conflicting shared assignment; the product vanishes as above. Equality of target vertices is covered by column orthogonality. These are exactly both adjacency/nonadjacency mismatch conditions. Hence U is an operator-valued rectangular subgraph witness on the nonzero Hilbert space C⁴ exactly as in the original question.

### 4. Every graph quantum isomorphic to H is actually isomorphic to H

We give the argument for any magic unitary W with entries in any nonzero unital C*-algebra, without a tracial assumption or finite-dimensional restriction. Let F be any ordinary graph quantum isomorphic to H, with the 29×29 matrix W having rows indexed by F and columns H. Then W A_H=A_F W (Weber Lemma 2.13), and W has row and column sums equal to identity. Applying to the all-ones vector gives W d_H=d_F, so multiplying the x-th row equation by w_{xy} using row orthogonality gives
\[
(d_H(y)-d_F(x))w_{xy}=0.
\]
Thus W is supported only on equal degrees. Degree multiplicities are equal: sum the entries in columns of any fixed degree using their column sums, or in rows of that degree using their row sums, to get respectively the numbers of vertices of the degree times the identity. Since the algebra is nonzero, the numbers coincide.

Each marker b_j has a degree appearing exactly once in H. Therefore F has precisely one corresponding marker b'_j, and the only nonzero entry in that marker column and row is w_{b'_j,b_j}=1. For every x in F the b_j-column of the intertwining equation gives
\[
\sum_y w_{xy} A_H(y,b_j)= (A_F W)_{x,b_j}=A_F(x,b'_j)1 .
\]
Multiplying by w_{xy} yields
\[
(A_H(y,b_j)-A_F(x,b'_j))w_{xy}=0.
\]
Consequently every entry connecting a core row x to a core column y vanishes unless all five adjacency bits of x to the recognized marker vertices match the code k(y). The codes are distinct, and core rows cannot connect to markers by degree. Thus each core row has at most one possible nonzero entry. Its row sum forces exactly one entry equal to identity. Column sums then force these identities to form a permutation. Marker rows were already prescribed. Hence W is an ordinary permutation matrix times the unit; the intertwining equation proves a genuine ordinary graph isomorphism F≅H. In particular F has no clique6. The proof does not assume a chosen quantum isomorphism preserves the witness U or any particular vertices in Γ₁.

### Conclusion

The actual Γ₁=K₆ and Γ₂=H (29 vertices, 221 edges) satisfy the literal rectangular quantum subgraph hypothesis of Weber's P3.7. Every completion Γ₁′ necessarily still contains its original K₆, even under a weak interpretation allowing arbitrary additional edges or labels. But any graph quantum isomorphic to Γ₂ is ordinary isomorphic to H and has no K₆. Thus no completion exists. The negative answer is robust to representations in arbitrary nonzero unital C*-algebras and not merely a failure to extend the initially supplied rectangular magic array.

A simpler, larger alternative marker construction is to attach i private pendant leaves to core vertex i=0,…,23. The resulting graph has 300 vertices, 444 edges, unique core degrees 14,…,37 and all remaining vertices degree1. The degree relation forces each core adjacency to be preserved in every quantum-isomorphic graph, and degree1 vertices cannot participate in K₆. The compact 29-vertex witness above proves the stronger ordinary-isomorphism-class statement directly. No claim of minimum order, no compilation or external publication.

---

## A 25-vertex counterexample to Weber's graph-completion Problem 3.7

This is a smaller alternative to the complete 29-vertex proof above. It answers the same question using the same Pauli rectangular injection; both independent mathematical audits passed. The smaller graph uses just one extra marker and an explicit two-step degree-neighbor refinement instead of the five-marker bit code.

### 1. Exact target and rectangle

Use the six contexts R₁,R₂,R₃,C₁,C₂,C₃, indexed 1–6, and the 24-vertex consistency graph H₀ of the inconsistent Mermin–Peres square, exactly as in the main proof. In each context order the four legal sign triples lexicographically, −1 before +1. Number the 24 vertices 0,…,23 in that order, four vertices per context. Add one marker b, adjacent to precisely
\[
S=\{1,2,3,5,12,13,15,20,21,22,23\}.
\]
This gives actual simple graph H with 25 vertices, 168+11=179 edges, connected. Its marker has degree 11, and core vertices have degrees 14 or 15. H has no K₆: the original 24-core has none, and a clique containing b can have at most four core vertices because S occupies only contexts 1,2,4,6. The same six-context Pauli spectral projections yield the actual 6×25 rectangular magic injection from K₆; the new marker column is identically zero.

### 2. Refinement preserved by arbitrary operator-valued quantum isomorphisms

Let F be any graph quantum isomorphic to H, via magic matrix W over any nonzero unital C*-algebra with rows indexed by F and columns by H, and W A_H=A_F W. Suppose vertex partitions by common numeric labels ℓ on H and ℓ′ on F satisfy w_xy=0 unless ℓ′(x)=ℓ(y). For any label q let χ_q^H and χ_q^F be their 0–1 indicator column vectors. Magic row sums imply W χ_q^H=χ_q^F times identity. Intertwine adjacency:
\[
W(A_H \chi_q^H)=A_F W\chi_q^H=A_F\chi_q^F .
\]
Multiply the x-row equation by w_xy. Row orthogonality says w_xy must vanish unless \((A_H\chi_q^H)(y)=(A_F\chi_q^F)(x)\), i.e., their neighbor counts into label q agree. Thus support is preserved under simultaneous refinement by old label and the vector of all old-class neighbor counts. Start from the one-class partition to get ordinary degree labels, then refine twice. If the resulting labels on H are all distinct, W has at most one possible nonzero per row and is an ordinary permutation by row/column sums, giving ordinary graph isomorphism.

### 3. Exact finite refinement table (no heuristic claim)

The degree partition on H distinguishes marker b (degree 11) and marked (15) from unmarked (14) cores. Its first refinement retains b separately; for a core vertex i the class is encoded by \((m_i,k_i)\), where \(m_i=\mathbf 1[i\in S]\) and \(k_i\) is the number of marked CORE neighbors of i. These are the original degree and the count into degree 15. The other two counts are determined by these (marker adjacency m_i and degree-14 neighbors 14−k_i). The nine core classes in the following fixed order are
\[
(0,10),(0,5),(0,6),(0,7),(0,8),(0,9),(1,4),(1,5),(1,6).
\]
The table lists each core index, its first class, and its counts of core neighbors belonging to these nine classes:
\[
\begin{array}{r|c|rrrrrrrrr}
i&(m_i,k_i)&1&2&3&4&5&6&7&8&9\\\hline
0 &(0,5)&0&0&1&4&3&1&1&2&2\\
1 &(1,5)&1&0&1&4&2&1&0&2&3\\
2 &(1,4)&0&0&1&5&3&1&0&1&3\\
3 &(1,4)&1&0&1&5&2&1&1&1&2\\
4 &(0,6)&0&1&0&3&3&1&3&2&1\\
5 &(1,6)&1&1&0&3&2&1&2&2&2\\
6 &(0,7)&0&1&0&2&3&1&2&3&2\\
7 &(0,7)&1&1&0&2&2&1&3&3&1\\
8 &(0,7)&0&1&1&3&0&2&2&4&1\\
9 &(0,7)&1&1&1&3&1&0&3&2&2\\
10&(0,8)&0&1&1&2&0&2&3&1&4\\
11&(0,8)&1&1&1&2&1&0&2&3&3\\
12&(1,6)&1&1&1&0&3&2&1&3&2\\
13&(1,5)&1&1&0&4&1&2&1&3&1\\
14&(0,7)&1&0&1&2&1&2&3&2&2\\
15&(1,6)&1&0&0&2&3&2&3&2&1\\
16&(0,8)&0&1&1&3&1&0&2&3&3\\
17&(0,9)&0&1&0&3&1&0&2&3&4\\
18&(0,9)&0&0&1&3&1&0&2&4&3\\
19&(0,10)&0&0&0&3&1&0&2&4&4\\
20&(1,6)&1&0&0&3&2&2&1&2&3\\
21&(1,5)&1&0&1&3&2&2&1&2&2\\
22&(1,5)&1&1&0&3&2&2&1&1&3\\
23&(1,4)&1&1&1&3&2&2&1&1&2
\end{array}
\]
Each row sums to 14. The counts in the last three columns sum to k_i, as expected. All 24 pairs of first class and nine-count vector are distinct (and b is already a singleton). Thus after two refinements beyond degree the target's labels are all unique. The table comes directly from the exact adjacency rule: different same-side contexts are joined, different opposite-side contexts agree on their shared coordinate, and no edges within a context.

For completely reproducible verification, the following short JavaScript performs only exact integer operations:
~~~js
let V=[];
for(let c=0;c<6;c++) for(let b=0;b<8;b++) {
  let t=[(b>>2&1)?1:-1,(b>>1&1)?1:-1,(b&1)?1:-1];
  if(t.reduce((a,x)=>a*x,1)===(c===5?-1:1)) V.push({c,t});
}
let S=new Set([1,2,3,5,12,13,15,20,21,22,23]);
function adj(a,b){
  if(a.c===b.c)return false;
  if((a.c<3)===(b.c<3))return true;
  if(a.c>=3)[a,b]=[b,a];
  return a.t[b.c-3]===b.t[a.c];
}
let A=V.map(a=>V.map(b=>+adj(a,b)));
let K=A.map((a,i)=>[+S.has(i),a.reduce((s,x,j)=>s+x*+S.has(j),0)].join(","));
let C=[...new Set(K)].sort();
let R=K.map((k,i)=>[k,...C.map(q=>A[i].reduce((s,x,j)=>s+x*+(K[j]===q),0))]);
if(V.length!==24||C.length!==9||new Set(R.map(r=>r.join(";"))).size!==24)throw Error("refinement");
if(A.some(row=>row.reduce((s,x)=>s+x,0)!==14))throw Error("degree");
console.log(C,R,"PASS, 25 vertices and 179 edges");
~~~
No floating-point calculation, no condition on representation dimension, and no assumed equivalence from a colored graph. Hence every ordinary graph quantum isomorphic to this actual 25-vertex H is ordinary isomorphic to it and K₆-free. Weber's original completion question fails as before. No minimal-order assertion; no compile.
