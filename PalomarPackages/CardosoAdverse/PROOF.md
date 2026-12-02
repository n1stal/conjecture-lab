# An infinite family of counterexamples to Cardoso's adverse graph conjecture

**Author:** Jaime Nistal.
**AI-assisted research, proof development and formalization:** OpenAI Codex/Dot.

## 1. Statement and result

Domingos M. Cardoso's [A survey on graphs with convex quadratic stability number](https://arxiv.org/abs/1811.05516v1), equation (11) and Section 4 (Conjecture 4.2), defines the convex quadratic-programming upper bound
\[
\nu(G)=\max_{x\in\mathbb R^{V(G)},\,x\ge 0}\left(2\mathbf 1^\top x-x^\top\left(I+\frac{A_G}{-\lambda_{\min}(A_G)}\right)x\right)
\]
for a graph with edges. It calls a graph adverse if it has no isolated vertices, both $\nu(G)$ and $\lambda_{\min}(A_G)$ are integers, and deleting the open neighborhood of any vertex leaves both these numbers unchanged. It calls the graph a Q-graph if $\alpha(G)=\nu(G)$, where $\alpha(G)$ is its independence number. Conjecture 4.2 asserts that every adverse graph is a Q-graph. The assertion also appears in Cardoso and Luz, *A simplex like approach based on star sets for recognizing convex-QP adverse graphs* (Journal of Combinatorial Optimization, 2016).

**Theorem.** For every even integer $q\ge 6$, the cyclic Latin square graph $G_q$ on $(\mathbb Z/q\mathbb Z)^2$, with distinct vertices adjacent precisely when their rows, columns or row-plus-column symbols agree, is adverse but not a Q-graph. More precisely,
\[
\lambda_{\min}(A_{G_q})=-3,\qquad \nu(G_q)=q,\qquad \alpha(G_q)=q-1.
\]
The first two equalities also hold for the graph obtained by deleting the open neighborhood of any vertex.

This refutes the conjecture by an infinite family; it does not merely test a bounded case. Each graph is connected (one can change row and column successively), noncomplete (e.g. $(0,0)$ and $(1,1)$ are nonadjacent), and has no isolated vertices (e.g. every cell's column coordinate can be changed while keeping its row).

## 2. An elementary incidence certificate for eigenvalues and the QP

Let $L_0(r,c)=r$, $L_1(r,c)=c$, and $L_2(r,c)=r+c$, all modulo $q$. Each of the three line families has $q$ lines of $q$ cells each. Any two lines from distinct families meet in exactly one cell, and distinct cells agree in at most one line family. These follow by solving two of the three equations for the row and column.

For a real vector $x$ on the cells define the line sum
\[
b_{a,s}(x)=\sum_{u: L_a(u)=s}x_u,\quad a=0,1,2,\ s\in\mathbb Z/q\mathbb Z.
\]
Counting agreements with a fixed cell $u$ gives
\[
\sum_{a=0}^2 b_{a,L_a(u)}(x)=3x_u+(A_{G_q}x)_u.
\tag{1}
\]
Multiplying by $x_u$ and summing all cells gives
\[
\sum_{a,s} b_{a,s}(x)^2=3\sum_u x_u^2 + x^\top A_{G_q} x.
\tag{2}
\]
Equivalently, the matrix $A_{G_q}+3I$ is the Gram matrix of the row/column/symbol incidence matrix. In particular the adjacency quadratic form is bounded below by $-3\sum_u x_u^2$. This lower bound holds on every induced subgraph by extending its vectors by zero.

For any vertex $v$, take the signed six-cell vector $z$ supported on offsets from $v$ as follows:
\[
\begin{array}{c|ccc}
+1&(1,2)&(2,3)&(3,1)\\
-1&(1,3)&(2,1)&(3,2).
\end{array}
\]
All six cells are distinct. Their row multisets agree between signs, as do their column multisets and symbol multisets (both symbol multisets have offsets $3,4,5$). Thus every line sum of $z$ is zero. By (1), $A_{G_q}z=-3z$.

For $q\ge6$, all the displayed nonzero row, column and symbol offsets remain nonzero modulo $q$. Hence none of the six cells is adjacent to $v$. The same nonzero vector, restricted to the graph $G_q-N(v)$, is still an eigenvector of eigenvalue $-3$, since its support is retained. With (2), this certifies that $-3$ is exactly the least adjacency eigenvalue of both graphs. This explicit witness avoids any assumption about the spectral multiplicities of Latin square graphs.

At that eigenvalue, the QP objective is
\[
2\sum_u x_u-\sum_u x_u^2-\tfrac13x^\top A_{G_q}x
=q-\tfrac13\sum_{a,s}(b_{a,s}(x)-1)^2.
\tag{3}
\]
Indeed each cell is counted in three line sums, and there are $3q$ lines; expand the squares and use (2). In particular the right-hand side is at most $q$ for every vector, regardless of nonnegativity. If every line sum is $1$, equality is attained.

For each $v$, define the nonnegative vector
\[
x^{(v)}_u=\begin{cases}
1 & u=v,\\
0 & u\in N(v),\\
1/(q-2) & \text{otherwise}.
\end{cases}
\tag{4}
\]
The three lines through $v$ have sum $1$. A line not through $v$ meets the other two lines through $v$ in two distinct cells, so exactly two of its $q$ cells are excluded, leaving $q-2$ cells of value $1/(q-2)$. Its sum is also $1$. Thus (4) attains $q$ in (3), and is supported on $G_q-N(v)$. Consequently both QP values are exactly $q$, simultaneously with the unchanged eigenvalues.

For clarity, the formal proof checks (4) algebraically using the equivalent indicator expression
\[
x^{(v)}_u=\frac{1-\sum_{a=0}^2\mathbf 1_{\{L_a(u)=L_a(v)\}}+q\mathbf 1_{\{u=v\}}}{q-2}.
\]
In a fixed line, each other-family indicator has sum $1$, the same-family indicator has sum either $q$ or $0$, and the last indicator has sum either $1$ or $0$. This yields line sum $1$ identically. Since the least eigenvalue and QP optimum are integers, and there are no isolated vertices, all adverse conditions are met.

## 3. Exact independence number

Any independent set has distinct rows, columns and symbols, so its cardinality is at most $q$. If a set of $q$ independent cells existed, all three coordinate maps would be bijections from that set onto $\mathbb Z/q\mathbb Z$. Writing
\[
T=\sum_{r\in\mathbb Z/q\mathbb Z}r=\frac{q(q-1)}2\pmod q,
\]
the sum of the symbol coordinates would consequently equal $T$, while the identity "symbol = row + column" says it equals $T+T$. Hence $T=0$ in $\mathbb Z/q\mathbb Z$. For even $q=2m$, however, $T=m(2m-1)\equiv -m\not\equiv0\pmod{2m}$. This contradiction gives $\alpha(G_q)<q$.

An independent set of size $q-1$ is explicit. For $q=2m$, use rows $r=0,\ldots,2m-2$ and set the column to $r$ for $0\le r<m$ and to $r+1$ for $m\le r\le2m-2$. Rows and columns are distinct. The first block has symbols $0,2,\ldots,2m-2$, and the second block has symbols $1,3,\ldots,2m-3$ modulo $2m$. All symbols are distinct. Thus $\alpha(G_q)=q-1$ as claimed.

This completes the proof that every $G_q$ of even order at least six is adverse but not a Q-graph.

## 4. Formalization and fidelity

The Lean development uses actual Mathlib finite simple graphs and its `SimpleGraph.indepNum`, not an abstract surrogate. For a finite induced subset, a real vector on the induced graph corresponds exactly to its zero extension to the full vertex set. The definition `leastOn` requires both a nonzero eigenvector supported on the retained vertices (with the adjacency action equation on retained vertices) and a Rayleigh lower bound on every supported real vector. These certify the exact least eigenvalue of the induced real symmetric adjacency matrix: the equation supplies an eigenvalue at the asserted number, and the lower bound implies no real eigenvalue can be smaller. The definition `valueOn` requires attainment by a supported nonnegative real vector and an upper bound on all such vectors. Thus it directly models the source maximization without any assumption of attainment, compactness, or a numerical eigensolver.

The Lean proof includes:

- the exact adjacency/line incidence identities (1) and (2);
- the exact line-size and intersection arguments and expansion (3);
- the explicit nonzero six-cell eigenvector and QP optimizer on every retained-neighborhood subgraph;
- the modular parity obstruction and explicit near-transversal;
- the equivalence of the independent-set predicate with Mathlib's predicate, uniqueness of least-value and QP certificates, and the final actual Mathlib independence number.

The selected theorem `Cardoso.not_conjecture42` refutes the universal source conjecture. The theorem `Cardoso.cyclic_counterexamples` proves the infinite family, and `Cardoso.cyclic_parameters` certifies its exact parameters. All pass Lean's kernel using only `propext`, `Classical.choice`, and `Quot.sound`; there are no extra axioms, assumed spectral formulas, or native computations.

## Attribution and prior work

The conjecture and QP setting are due to Domingos M. Cardoso and Carlos J. Luz. Cyclic Latin squares and the parity obstruction to a full transversal are classical. The new contribution is their application, via explicit incidence, optimal-vector and eigenvector certificates, to refute the adverse graph conjecture by an infinite family and verify the full argument in Lean. Searches of the source's citation trail and the literature for the conjecture's disproof, adverse Q-graphs, and cyclic Latin square counterexamples on 2 December 2026 found no prior resolution. This is a self-assessment of novelty, not an assertion of author endorsement or human peer review.
