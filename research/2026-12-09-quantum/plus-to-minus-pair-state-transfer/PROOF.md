# Kim–Monterde et al. (2024), §9 Question 1 explicit connected plus-to-minus PST existence — complete positive answer

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## Original exact question
Sooyeong Kim, Hermie Monterde, Bahman Ahmadi, Ada Chan, Stephen Kirkland, Sarah Plosker, *A generalization of quantum pair state transfer*, arXiv:2404.16654v1 (April 25 2024), v2 (July 29 2024), Quantum Information Processing 23 (2024), 369, DOI 10.1007/s11128-024-04574-9. Exact primary https://arxiv.org/html/2404.16654v2 §9 Further questions, item 1, lines 1144–1156. The item proposes investigating variable s,r and expressly asks:
“Does there exist a connected graph admitting adjacency perfect s-pair state transfer from ... [e_a+e_b] to ... [e_α−e_β]?”
(Bracket notation only transcribes displayed mathematics.) 
Scope is **this explicit yes/no existence question** within item 1, not a complete classification of general complex s,r from the preceding broader investigation prompt, nor §9 items 2/3. Section 1 lines 49–67 explicitly uses U_M(t)=exp(−itM), simple connected undirected unweighted graphs unless stated; s-pair states normalized by sqrt(1+|s|²), distinct vertices within each pair, not necessarily adjacent. Original motivating disconnected K2 ∪ C4 example uses the *same* a,b in initial plus and target minus, so overlap across pairs is allowed. Our witness uses all four vertices distinct, overcoming even stronger interpretation. It is an actual ordinary unsigned adjacency graph, not weighted/signed, and is bipartite.

## Theorem
For every positive integer k there exists an ordinary simple connected unweighted bipartite graph on 4+52k² vertices, 100k² edges, with four distinct vertices a,b,α,β such that its adjacency walk at t=π/(2k) satisfies
exp(−itA_G) ((e_a+e_b)/sqrt(2)) = − (e_α−e_β)/sqrt(2).
In particular k=1 gives an explicit 56-vertex 100-edge witness. This is complete positive answer to the literal connected existence question above.

### Exact graph
First vertex part L={a,b,α,β}. Right part R consists of these **distinct new vertices**, no other vertices:
1. For each unordered pair among the first three a,b,α, create k² right vertices adjacent precisely to its two listed left endpoints. Thus 3k² vertices.
2. For each i∈{a,b,α}, create 15k² right vertices adjacent precisely to i and β. Thus 45k² vertices.
3. Create 4k² right vertices adjacent to β alone.
No edges within either part, no other edges. Different right vertices may have equal neighborhoods but are distinct graph vertices, so there are no multiedges. Every left i≠β is connected to β through at least one common right vertex, and each right vertex has a neighbor. Hence connected. Right vertices total 52k²; edges 2(3k²+45k²)+4k²=100k². In particular k=1 left degrees (17,17,17,49), all right degrees 1 or 2.
  
### Exact transition calculation
Let N be the 4 × 52k² ordinary 0/1 bipartite incidence block, entries 1 for adjacency between L and R. Write A=[[0,N],[Nᵀ,0]]. Then A²=diag(NNᵀ,NᵀN). By literal neighborhood counts,
NNᵀ=k² M, with
M = [[17,1,1,15],
     [1,17,1,15],
     [1,1,17,15],
     [15,15,15,49]].
Diagonal entries are degrees; offdiagonals are numbers of common right neighbors. Every entry exact.

Let v=(1,1,1,−1), w=(1,1,1,3), z=(1,1,−2,0), all real column vectors in L order a,b,α,β. v,w orthogonal, squared lengths 4,12, z orthogonal to both. The exact identity
M = 16 I − 3 vvᵀ + 4 wwᵀ
is checked entrywise. Thus Mv=4v, Mw=64w, Mz=16z. Extend each vector by zeros to R, denoted hat v etc. It follows that A² hat v=(2k)² hat v, A² hat w=(8k)² hat w, A² hat z=(4k)² hat z.

For any real or complex vector h with A²h=r²h and r>0, direct even/odd splitting of the absolutely convergent matrix exponential series gives
exp(−itA)h = cos(rt)h − i sin(rt)/r · Ah.
Proof by induction: A^(2m)h=r^(2m)h and A^(2m+1)h=r^(2m)Ah. At t=π/(2k), frequencies r=2k,8k,4k give phases −1,+1,+1 and all sine terms zero. Hence U hat v=−hat v, U hat w=hat w, U hat z=hat z.

Set x=e_a+e_b, y=e_α−e_β on full graph. Integer identities (on L and zero on R) are
6x=3 hat v+hat w+2 hat z,
6y=3 hat v−hat w−2 hat z.
Therefore 6Ux=−3 hat v+hat w+2 hat z=−6y, so Ux=−y. Both x and y have norm sqrt(2), and their supports are disjoint. Dividing by sqrt(2) proves the literal normalized state perfect transfer with phase η=−1 and positive time t. No approximation, weighted quotient, or unverified numerical eigenvalue condition.

### Earlier larger exact examples (not needed)
88-vertex all-four-distinct graph using M=16I+5 vvᵀ+4wwᵀ, diag first3=25, mutual offdiag9, cross β7, βdiag57; 9 right per first3 pair, 7 per iβ, 36 β leaves. Eigenvalues 36(v),64(w),16(z), phase flip similarly. 
An overlapping-endpoint 1365-vertex witness preceded this construction, superseded by 56. No optimality claim for size.

## Bounded novelty preflight and adjacent prior work
- Original arXiv v2 Section 9 item 1 explicitly open with disconnected motivating example. Full-text published version unavailable through current web; exact DOI citation as above; no claim final wording differs. Introduction §1 line54 explicitly unsigned, unweighted, simple, connected assumption. 
- Godsil–Kirkland–Mohapatra–Monterde–Pal, *Quantum walks on finite and bounded infinite graphs*, arXiv:2510.05306v1 (Oct2025), https://arxiv.org/html/2510.05306v1 Theorem7/Corollary8 lines381–386 construct **signed** graphs with one negative edge for plus-to-minus. Its conclusion line625 specifically distinguishes the desired unweighted undirected connected plus↔pair question, asking characterization. Our positive graph has every actual edge weight +1. Thus their signed construction does not resolve the literal unweighted 2024 existence question.
- Kirkland–Monterde–Plosker, *Perfect (s,r)-state transfer*, arXiv:2609.10713v1 (Sep2026), https://arxiv.org/html/2609.10713v1. Reviewed full-text §3 complete graphs (regular Perron rules out plus→minus), complete bipartite adjacency and Laplacian, stars/generalizations, §4 fractional revival. Complete bipartite unweighted adjacency cases cannot map plus→minus: with normalized Perron basis the ±√(ab) eigenvectors have fixed magnitudes on two parts, one changes sign across parts. A plus support wholly in one part gives equal nonzero magnitudes in both eigenvectors, target minus across parts gives unequal magnitudes; a minus support wholly in one part is orthogonal to Perron; if both spans across parts, magnitudes of sums/differences swap and cannot match. The stars/cone example uses complex conjugate s; §4 generic 2/3 fractional revival constructions conclude r=conj(s) in explicit corresponding cases, not s=1,r=-1; K2 Cartesian case s=1 remains plus. No explicit unweighted plus→minus witness found. Generic support criterion of course applies to our example and is not new.
- Exact title/author/“plus state and a pair state”/unweighted/connected/adjacency/Section9 indexed searches, Conjectures.io, TrureTuring, LTS, clopen, Palomar/Delphi (direct Palomar access previously 403) found no matching ordinary unsigned witness. Coverage bounded. LAIF full HTML arXiv:2612.01141v1 author search Monterde previously no match. No external novelty confirmation.
- The newer signed-paper asks **characterization**, which this existence construction does not answer, and the 2026 (s,r) paper pursues broader theory; do not overstate as solving these papers' full classifications.
