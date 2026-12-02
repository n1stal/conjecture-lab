# Disproof of Jiang–Polyanskii Conjecture C

Source: Zilin Jiang and Alexandr Polyanskii, Forbidden subgraphs for
graphs of bounded spectral radius, with applications to equiangular
lines, arXiv:1708.02317 (v3 May 2019; published Israel Journal of Mathematics 236 (2020), 393–421), concluding
Conjecture C (PDF p.16). For every positive lambda there should be a
finite family of graphs of spectral radius >lambda such that every
connected graph avoiding those subgraphs, when lambda is its second
largest eigenvalue, has lambda multiplicity <= |V|/kappa(lambda).
kappa(lambda) is the least order of a graph with spectral radius lambda,
or infinity if none exists. In particular with kappa=infinity it says
no such graph can have second eigenvalue exactly lambda. Search using
exact source names, title, Conjecture C and MathDB found no later
resolution. The original equiangular-line conjecture B has been solved
by Jiang–Tidor–Yao–Zhang–Zhao (2021), using a different sublinear
multiplicity bound; this does NOT resolve the stronger forbidden-family
Conjecture C. Its finite-kappa case follows from that sublinear bound
once a high-degree star is among forbidden graphs. Our counterexample
is in the infinite-kappa case. Related work: Carl Schildkraut, arXiv:2302.12230, Theorem 5.8 and Corollary 6.3, uses graph lifts in a different spectral-radius-order problem. The obstruction here is the simultaneous bound on the radius of every bounded-order subgraph, and the exact prescribed second eigenvalue with infinite spectral-radius order.

## Counterexample family

Fix b=2002. Base graph has two labelled blocks of b vertices: first
K_b (degree d=2001), second K_b minus a perfect matching (degree 2000),
and cross perfect matching between corresponding indices. For any
N, take independent uniform random N-lift of every base edge (uniform
bijection of Fin N). Graph is *simple*: edges between distinct base
fibres and independent matchings only one per base edge. Each block
contains b*N vertices; every vertex has exactly one cross-edge.

We will prove for every K there is a lift G with:

(i) each induced block has edge expansion at least 200: for every
nonempty S in that block with |S| <= bN/2, at least 200|S| edges leave
S within its block;
(ii) every subset of at most K vertices spans at most its own size
edges. Hence every subgraph with <=K vertices is a pseudoforest, since
every component inherits the same edge bound.

All finite probabilities below on product of permutation spaces, no
random graph theorems needed. For each fixed N, sample finite tuples
of bijections uniformly.

## Internal expansion

A cut subset of size s in one block has fibre counts a_v summing to s.
Let E = number of internal edges in S, and mu=sum_(base edges uv)
a_u a_v/N. If the edge boundary is <200s then
E > (degree-200)s/2 >= 900s. We bound the stronger event E>=900s.

Orient base edges arbitrarily. Index potential internal-edge successes
by (base edge uv, source index x in S_u); there are <=2002s potential
indicators. A subset J of k indicators requires mutually distinct
prescribed sources per matching to land in S_v. For r such sources in
one matching, probability = (a_v)_r/(N)_r <= (a_v/N)^r (zero if r>a_v).
Independence across base edges multiplies these bounds.

For s small (s<=N/1000), union over subsets of 900s successes:
 P(E>=900s) <= 2^(2002s)*(s/N)^(900s).
The number of cuts of size s is choose(bN,s) <= (3bN/s)^s:
coefficient bound in (1+x)^(bN)<=exp(bNx) with x=s/(bN),
and exp(1)<3. Thus union bound for fixed s small:
 [3b*2^2002*(s/N)^899]^s
 <= [6006*2^2002/1000^899]^s
 < (2^-6076)^s, since 6006<2^13,1000>2^9.

For s large (N/1000<=s<=bN/2), use exponential moment:
 2^E = product_(indicators j) (1+I_j)
      = sum_(J subsets) product_(j in J) I_j.
Taking expectation and the indicator subset bound gives
 E[2^E] <= product_(uv) (1+a_v/N)^a_u
          <= exp(mu).
mu <= s²/(2N) <= b*s/4 <= 501s.
Hence E[2^E] <=3^(501s)<2^(835s) since 3^3<2^5.
Markov gives P(E>=900s) <=2^(-65s).
For s>=N/1000, number of cuts <=(3b*1000)^s <2^(23s).
The union bound is <2^(-42s).

Both estimates are at most (1/16)^s. Summing over positive sizes
within the finite range gives a bound at most (1/16)/(1−1/16)=1/15<1/8
for failure of expansion in each block. Thus failure in either block
has probability at most 1/4, the conservative bound used in Lean.

## Local pseudoforest

For any fixed set W of v<=K vertices, choose v+1 distinct potential
edges within W. Incompatible constraints within a matching have
probability 0; otherwise r prescribed source-target pairs in a
matching occur with probability 1/(N)_r. Here r<=K+1 because there are at most K+1 prescribed edges. Hence for N>=2(K+1) the total
probability all v+1 edges occur is <=(2/N)^(v+1). The number of choices of an ordered v-tuple of vertices is at most
(2bN)^v; the number of ordered (v+1)-tuples of ordered pairs of indices
in that tuple is at most (v²)^(v+1). The finite union bound therefore
gives at most (2b)^v (v²)^(v+1) 2^(v+1)/N for bad sets of size v.
Summing over 0≤v≤K gives a finite constant C(K)/N, exactly the
constant used in the formal proof.
Take natural N sufficiently large that this bound <1/4.
By union bound at least one sampled lift has (i) and (ii).

A graph with every connected component edges<=vertices is a pseudoforest.
Equivalently, for every edge subset its union of endpoints has size
at least the number of edges, so Hall’s marriage theorem assigns each
edge a distinct incident endpoint. Orient each edge away from its
assigned endpoint. Outdegree <=1,
indegree <=Delta=2002. For any real vector x, adjacency form
 2 sum_(u->v) x_u x_v <= sum_(u->v) (50 x_u²+x_v²/50)
 <= (50+2002/50)||x||² < 100||x||².
Therefore every subgraph of G of order <=K has adjacency largest
eigenvalue <=100.

## Exact spectral conclusion and infinite radius order

The two coordinate-constant block vectors span an invariant subspace.
Adjacency action in this subspace is the real symmetric quotient
 [[2001,1],[1,2000]], with eigenvalues
   lambda_minus=(4001-sqrt5)/2,
   lambda_plus=(4001+sqrt5)/2.

On the orthogonal complement (sum zero separately on each block),
Cheeger's inequality gives each block adjacency upper bound d-h²/(2d)
with h=200 and d<=2001, and h²/(2d)>9. The one-to-one cross matching
adds adjacency form <=||x||² by 2ab<=a²+b². Thus the whole complement
has Rayleigh quotient <=1993 (even crude), strictly below lambda_minus
>1999. Exactly lambda_plus and lambda_minus are the top two eigenvalues.
Each block is connected by expansion and cross matching ensures G
connected.

For completeness, elementary finite Cheeger derivation: choose a median
m of a real mean-zero vector f, write u=(f-m)_+, v=(m-f)_+, each supported
on <=half the vertices. Then E(f)=sum_edges(f_i-f_j)^2 >= E(u)+E(v),
and ||u||²+||v||²=||f-m||²>=||f||². For nonnegative u, coarea over finitely
many distinct squared values gives
 h||u||² <= sum_edges |u_i²-u_j²|.
Cauchy–Schwarz bounds the RHS by sqrt(E(u)*sum_edges(u_i+u_j)^2),
and the second sum <=2d||u||². Therefore E(f)>=h²/(2d)||f||².

The minimal polynomial of lambda_minus over Q is
 X²-4001 X+(2001*2000-1) (discriminant 5 is nonsquare).
If any finite graph adjacency characteristic polynomial had
lambda_minus as root, it would also have lambda_plus as root by
irreducibility. Hence no graph has largest eigenvalue lambda_minus:
kappa(lambda_minus)=infinity. Yet G has second eigenvalue lambda_minus
of multiplicity exactly one (or at least one is enough).

Take any proposed finite forbidden family with spectral radii
strictly >lambda_minus. Let K be the maximum vertex count. Our graph
G avoids each, since every K-small subgraph has spectral radius <=100
<lambda_minus. Thus the proposed conclusion multiplicity<=|V|/infinity=0
is false. No finite forbidden family works. This disproves the entire
universal Conjecture C, not just an isolated finite-size conjecture.

## Formalization architecture

A. Formalize model of independent finite uniform permutations (product
of Sym(Fin N)), exact lift SimpleGraph, degree, blocks, adjacency forms.
B. Counting probability of compatibility matching constraints by
bijection of permutations with specified ordered values; product
probability, falling-factorial ratio monotonic. Derive expansion
union bound using finite set count and E[2^E] expansion.
C. Local-sparsity union bound (same model, simpler counting), existence
joint via finite union measure.
D. Deterministic Cheeger finite coarea/median and block quotient.
E. Pseudoforest orientation bound and characteristic polynomial
irrational conjugate bridge, actual spectral largest/second.
No probabilistic asymptotic theorem or other unproved lemma needed.
