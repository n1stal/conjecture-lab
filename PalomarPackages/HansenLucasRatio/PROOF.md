# A strict counterexample to the spectral-ratio maximizer in Hansen–Lucas Conjecture 25

Jaime Nistal (research direction), Codex (AI-assisted proof).

Hansen and Lucas, *Bounds and conjectures for the signless Laplacian index of graphs*, Linear Algebra and its Applications **432** (2010), 3319–3336, Conjecture 25, p. 3330, conjecture in the final sentence that the ratio of the largest signless Laplacian eigenvalue q1 to the algebraic connectivity a is maximized by the kite Ki(n, floor(n/3)+1) for every n≥6. The kite Ki(n,k) consists of a k-clique with a pendant path on the remaining n−k vertices, joined to a vertex of the clique.

We give a strict counterexample, not just an extra equality case. For n=7, the prescribed clique size is 3, but the clique size 4 gives a larger ratio.

## Exact comparison

Number vertices 0,...,6, with 0,...,k−1 forming the clique and consecutive tail edges from k−1 to 6.

For a vector x with real entries, write N(x)=∑ x_i², Q_k(x)=∑_{uv in E}(x_u+x_v)² and L_k(x)=∑_{uv in E}(x_u−x_v)². The Rayleigh characterizations give q1=max Q_k/N over nonzero x, and a=min L_k/N over nonzero x of sum zero. Both kites are connected since they contain the consecutive Hamiltonian path.

For k=3 we certify
$$
 Q_3(x)\le (467/100)N(x),\qquad
 L_3(x)\ge (224/1000)N(x)\quad\text{if }\sum_i x_i=0.
$$
The first inequality follows from the exact positive LDL factorization of (467/100)I−(D+A), and the second from the positive LDL factorization of the form L_3−(224/1000)N on the mean-zero subspace after substituting x_6=−∑_{i=0}^5 x_i. The full factorizations are printed in Solution.lean in Q3_bound and L3_bound. Lean verifies their polynomial identities by ring normalization and their nonnegativity by positivity of rational coefficients; these are not floating-point estimates.

For k=4 use the vector (100,100,100,139,34,8,1) in Q_4 and the mean-zero vector (100,100,100,70,−39,−137,−194) in L_4. Direct rational evaluation gives
$$
 q_1(Ki(7,4))\ge 323137/50542\ge 639/100,
 \qquad a(Ki(7,4))\le 13717/46413\le 296/1000.
$$
A separate exact LDL factorization gives L_4(x)≥N(x)/10 for every mean-zero x, confirming positivity without requiring external eigenvalue information.

Consequently,
$$
 \frac{q_1(Ki(7,3))}{a(Ki(7,3))}
 \le \frac{467/100}{224/1000}
 < \frac{639/100}{296/1000}
 \le \frac{q_1(Ki(7,4))}{a(Ki(7,4))}.
$$
All inequalities are exact and formally verified. This disproves the universal maximum-ratio claim. It makes no claim about the separate difference bounds or the true extremizer of the ratio among all connected graphs.

Source: [Hansen–Lucas, original paper p.3330](https://www.sciencedirect.com/science/article/pii/S0024379510000406/pdf#page=12).

## An infinite family of strict counterexamples

We also prove a much stronger, fully formalized statement: for every integer N≥100, the kite with clique size 3N strictly beats the prescribed clique of size 2N+1 when the total order is n=6N. In particular, the source's proposed clique proportion is wrong by a linear amount, not merely an integer rounding issue.

### Upper bound for the prescribed kite

Let the root be the distinguished clique vertex. Retain the spanning tree consisting of the star from that root to all other clique vertices and the original tail. For each tree edge e, let y_e be the increment of a vector x across the edge, oriented away from the root. Let S_e be the vertex set on the far side of e. For a mean-zero vector x we have

$$
n\sum_v x_v^2=\sum_{e,f} C_{ef}y_ey_f,
\qquad C_{ef}=n|S_e\cap S_f|-|S_e||S_f|.
$$

Indeed, the potential at each vertex minus its value at the root equals the sum of the increments on the unique root-to-vertex path. Expanding the variance of this sum of suffix indicators yields the displayed identity. Cauchy–Schwarz on the finite set of ordered edge pairs gives

$$
n\sum_v x_v^2\le
\left(\sum_{e,f}C_{ef}^2\right)^{1/2}\sum_e y_e^2.
$$

The tree energy on the right is at most the original kite Laplacian energy, because the original graph contains all tree edges.

For tail edges with suffix sizes t,u, the covariance entry is min(t,u)(n−max(t,u)). The other entries have absolute value at most n: two distinct leaves have disjoint singleton suffixes, each leaf is disjoint from the tail, and the diagonal value of a leaf is n−1. The root has no corresponding edge and can be included with a zero increment and zero covariance. Thus at most n² ordered pairs of other slots contribute a total of at most n⁴ to the sum of squares. For the prescribed kite, the tail has 4N−1 vertices. Extending the nonnegative triangular sum by one index and counting the diagonal twice gives

$$
\sum_{e,f}C_{ef}^2\le n^4+F_N,\qquad
F_N=2\sum_{s=1}^{4N}(6N-s)^2\sum_{t=1}^{s}t^2.
$$

Exact power sums give

$$
F_N=\frac{15872}{45}N^6+\frac{4352}{15}N^5+\frac{544}{9}N^4-\frac{52}{45}N^2-\frac{2}{15}N.
$$

For N≥100 the bound F_N+n⁴≤((88/1000)n³)² is proved by substituting N=100+u and checking that the difference has only nonnegative coefficients in u≥0. Consequently the algebraic connectivity of the prescribed kite is at least 1/((88/1000)n²). The elementary inequality q1≤2 times the maximum degree gives q1≤2(2N+1).

### Lower bound for the challenger

For the kite with clique size 3N and tail length 3N, set all clique values equal, and choose consecutive tail increments p(t)=t(6N−t), indexed by suffix size t=1,...,3N. Subtract the mean of the resulting potential. This does not change the energy, which is

$$
D_N=\sum_{t=1}^{3N}p(t)^2=N(3N+1)(432N^3-9N^2+3N-1)/10>0.
$$

The centered squared norm times n is exactly

$$
V_N=\sum_{t,u=1}^{3N}\min(t,u)(n-\max(t,u))p(t)p(u).
$$

Using the symmetric triangular sum, subtract its diagonal once to obtain

$$
V_N=2\sum_{s=1}^{3N}(6N-s)p(s)\sum_{t=1}^{s}tp(t)
-\sum_{s=1}^{3N}s(6N-s)p(s)^2.
$$

Exact power sums give

$$
V_N=\frac{948429}{560}N^8+\frac{3645}{4}N^7+\frac{7857}{40}N^6+\frac{81}{4}N^5
-\frac{117}{80}N^4-\frac{3}{35}N^2.
$$

The inequality V_N≥(3/50)n³D_N for every N≥1 follows by substituting N=1+u and checking nonnegative coefficients of the difference polynomial. The explicit centered test vector therefore gives a≤1/((3/50)n²). The graph's connectivity and positive lower bound on a are also certified by the same covariance inequality with the crude Frobenius bound 2n³. A test vector that is one on the clique and zero outside gives q1≥2(3N−1).

### Strict comparison

It follows that

$$
\frac{q_1(Ki(6N,2N+1))}{a(Ki(6N,2N+1))}
\le \frac{88}{1000}n^2\,2(2N+1)
<\frac3{50}n^2\,2(3N-1)
\le \frac{q_1(Ki(6N,3N))}{a(Ki(6N,3N))}
$$

for N≥100. The middle strict inequality is elementary linear arithmetic.

The formal proof includes the actual kite graph energy sums, their identification with the ordered-edge variational model, the tree-increment telescoping and variance identities, the covariance entry computation, the finite Cauchy–Schwarz estimate, each power-sum identity through degree seven proved by induction, and exact coefficientwise polynomial certificates for both margins. No limiting, numerical eigenvalue or transcendental approximation is used. The final statement is HL.infinite_ratio_counterexamples; it is independent of the seven-vertex LDL certificate.
