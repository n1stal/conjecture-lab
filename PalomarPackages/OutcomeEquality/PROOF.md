# An outcome-equality Bell facet attaining the no-signalling bound

**Jaime Nistal · December 3, 2026**  
AI-assisted construction and formal verification: OpenAI Codex.

[Typeset paper](paper.pdf) · [LaTeX source](paper.tex)

## Theorem

Faleiro, Hirsch, Zambrini Cruzeiro and Gisin conjectured that every facet other than the trivial positivity facets of the bipartite local **outcome-equality** polytope satisfies $L<Q<\mathrm{NS}=S$. The conjecture is the unnumbered paragraph immediately following the observation $k_{\rm NS}^*=2$ in [*Bell inequalities from outcome equalities*, arXiv:2603.17030v2](https://arxiv.org/html/2603.17030v2) ([journal article](https://doi.org/10.1103/wccm-zgnl)).

**Theorem.** There is a two-party facet with ten inputs and four outputs on each side whose local, quantum, no-signalling and signalling maxima are
$$L=5,\qquad Q=\mathrm{NS}=S=6.$$
The quantum maximum is attained by projective measurements on $\mathbb C^4\otimes\mathbb C^4$. The same inequality is a facet of the ordinary unprojected local Bell polytope as well. The projected polytope is exactly the projection used in the conjecture. It has dimension 100 and its exposed face has dimension 99.

This refutes $Q<\mathrm{NS}$. It does not refute the separate possibility that all nontrivial equality facets admit a quantum violation. Indeed our example *has* a quantum violation.

## 1. A functional using only equality

Let $z_{ij}=\sum_{c=0}^3 p(c,c\mid i,j)$ and $F(z)=\sum_{i,j=0}^9 W_{ij}z_{ij}$, where
$$
W=\begin{pmatrix}
0&1&0&-1&-1&0&0&0&-1&0\\
-1&0&1&0&0&0&0&0&0&-1\\
0&0&0&1&0&0&-1&0&0&-1\\
-1&0&0&0&0&0&-1&-1&-1&-1\\
0&0&0&-1&0&-1&0&-1&0&-1\\
0&0&-1&0&0&1&0&0&-1&-1\\
-1&-1&-1&-1&0&0&0&0&0&-1\\
0&0&-1&0&-1&0&-1&0&0&-1\\
-1&0&0&0&-1&0&0&1&0&-1\\
-1&-1&0&0&-1&0&-1&0&-1&1
\end{pmatrix}.
$$

There are six positive and 36 negative terms. Equivalently, choose uniformly among 42 tests: require equal answers on a positive entry and unequal answers on a negative entry. The probability of passing is $(36+F)/42$. Quantum players pass every test with certainty; classical players pass at most 41 out of 42 on average.

For the ray numbering below, pad each three-vector with a fourth coordinate zero and append $v_{13}=(0,0,0,1)$.
$$
\begin{array}{c|rrrrrrrrrrrrr}
t&0&1&2&3&4&5&6&7&8&9&10&11&12\\ \hline
(v_t)_1&0&0&0&0&1&1&1&1&1&1&1&1&1\\
(v_t)_2&0&1&1&1&-1&-1&-1&0&0&0&1&1&1\\
(v_t)_3&1&-1&0&1&-1&0&1&-1&0&1&-1&0&1
\end{array}
$$
Alice's inputs, in order, are rays $(1,2,3,5,6,7,8,9,11,13)$; Bob's are $(0,1,2,3,4,7,10,11,12,13)$. Each overlapping ray yields a positive term. Each negative term tests an orthogonal pair. The undirected graph of tested pairs is the orthogonality graph of the fourteen rays with exactly the edge $\{7,9\}$ deleted.

## 2. The classical maximum is 5

A local behavior is a convex combination of deterministic strategies. A deterministic strategy scoring 6 would have to synchronize both copies of every shared ray and give different colors to every pair joined by a negative test. It would therefore give a proper four-coloring of the tested graph.

The apex $13$ is joined to the other thirteen vertices. Its color is unavailable there. The coordinate axes $0,2,8$ form a triangle; call their colors $a,b,c$, respectively. Vertices $1,3$ are adjacent to each other and to $8$, so their colors are $a,b$ in some order. Similarly $5,11$ use $b,c$ in some order. Each of $7,9$ must use $a$ or $c$ because both are adjacent to $2$.

Each of the four body diagonals $4,6,10,12$ is adjacent to one of the following triples, respectively:
$$
(1,11,9),\qquad(3,11,7),\qquad(3,5,9),\qquad(1,5,7).
$$
Each triple must omit a color, else its body diagonal could not be colored. The four cases exhaust all possibilities:

| Color of $1$ | Color of $11$ | Vertex forced to have both $a$ and $c$ | Incompatible triples |
|:--:|:--:|:--:|:--|
| $a$ | $b$ | $9$ | first and third |
| $a$ | $c$ | $7$ | second and fourth |
| $b$ | $b$ | $7$ | second and fourth |
| $b$ | $c$ | $9$ | first and third |

Thus 6 is impossible. Deterministic scores are integers. These two words in the input orders above attain 5:
$$
A=(0,1,1,2,2,3,2,2,1,0),\qquad B=(3,1,1,1,3,3,3,1,1,0).
$$

## 3. A physical quantum strategy attaining 6

Share $|\Phi_4\rangle=\frac12\sum_{t=0}^3|t,t\rangle$. For input ray $v=(a,b,c,d)$, measure in the orthonormal basis obtained by dividing each of these four rows by $\|v\|$:
$$
(a,b,c,d),\quad(-b,a,d,-c),\quad(-c,-d,a,b),\quad(-d,c,-b,a).
$$
These are the right quaternion multiples of $v$ by $1,i,j,k$. Write $R_s$ for the signed permutation in row $s$. The squared absolute value of the product-basis amplitude is
$$
p(s,t\mid v,w)=\frac{\langle R_s v,R_t w\rangle^2}{4\|v\|^2\|w\|^2}.
$$
Both marginals are uniform by orthonormality. For equal outcomes the same orthogonal transformation applies on both sides, so
$$
p(=\mid v,w)=\frac{\langle v,w\rangle^2}{\|v\|^2\|w\|^2}.
$$
All six positive terms equal one; the 36 negative terms vanish. This is an actual normalized no-signalling quantum behavior attaining 6. Conversely, every normalized behavior, even signalling, satisfies $0\le z_{ij}\le1$, so $F\le 6$. The same bound therefore holds in arbitrary dimensions and for mixed states and general POVMs. No numerical outer approximation is involved.

## 4. Why this is a facet

The local projected polytope is the convex hull of the $10\times10$ matrices $z_{ij}=[a_i=b_j]$ for two four-color words. It contains both zero (use disjoint labels) and each standard unit matrix $E_{ij}$ (only the chosen Alice and Bob input use a shared third label). Thus it has affine dimension 100.

For the exposed face $F=5$, [data.json](data.json) supplies 100 pairs of four-color words. For each pair form the augmented row
$$
(1,[a_0=b_0],[a_0=b_1],\ldots,[a_9=b_9]).
$$
Each scores 5. Row reduction gives rank 100 over the prime field $\mathbb F_{1009}$. The short [standard-library verifier](verify.py) checks this against the displayed matrix. An integer minor is therefore nonzero over the reals. These tight points have affine dimension at least 99, and since $F$ is nonconstant they have affine dimension exactly 99.

A second certificate, checked in Lean, does not use this modular rank calculation. Given any linear functional constant on all tight words, subtract a multiple of $F$ so that its coefficient at $(9,9)$ vanishes. Each of the 99 comparisons in [FacetData.lean](FacetData.lean) uses two tight words whose equality patterns differ in just one coordinate outside those previously forced. Thus the corresponding coefficient must vanish. All coefficients vanish, proving that every such functional is a multiple of $F$. [FacetGeometry.lean](FacetGeometry.lean) converts this into the stated affine dimension of the exposed face via its annihilator.

## 5. A stronger fact: this is also an ordinary Bell facet

The same functional, applied to the 1,600 joint probabilities rather than just the 100 equality probabilities, supports a facet of the full local polytope of the $(2,10,4)$ scenario. Its affine dimension is 960 and the exposed face has dimension 959.

To obtain the ambient upper bound, keep just the constant coordinate, ten sets of three explicit marginal probabilities on each side, and the joint probabilities of the first three outcomes on each pair of inputs. The remaining outcome can be recovered by subtraction. Before fixing the normalization coordinate this gives $(1+10\cdot 3)^2=961$ linear coordinates; all deterministic tables have total probability one, leaving at most 960 affine dimensions.

For the lower bound on the face, [BellTrees.lean](BellTrees.lean) encodes 960 explicit pairs of deterministic words and a linear decoding map over $\mathbb F_2$. On word pair number $t$, the decoder returns the $t$th standard unit vector. [BellCertificate.lean](BellCertificate.lean) checks both that identity and that every one of these tables scores 5. Thus the 960 rows are linearly independent in the full joint-probability coordinates over $\mathbb R$: their integer decoding matrix has determinant odd, hence nonzero. The rows give affine dimension at least 959 on the face. The face is proper because the two constant all-zero words score $-30$. Together the upper and lower bounds force dimensions exactly 960 and 959. [OrdinaryFacet.lean](OrdinaryFacet.lean) checks this without using the projected-facet rank computation.

Finally, [FullResult.lean](FullResult.lean) proves that projecting the full local polytope gives precisely the equality polytope, and projecting the ordinary tight face gives precisely the equality tight face. This joins both assertions about the very same inequality; facetness in one space alone would not imply it in the other.

## Attribution and scope

The thirteen-ray configuration comes from [Yu and Oh](https://arxiv.org/abs/1109.4396). Its cone is the graph studied by [Mančinska and Roberson](https://arxiv.org/abs/1801.03542), who established the classical/quantum coloring separation. The quaternion construction for making four-outcome measurements from four-dimensional real orthogonal representations is due to [Cameron, Montanaro, Newman, Severini and Winter](https://arxiv.org/abs/quant-ph/0608016).

Perfect quantum strategies for tight ordinary Bell inequalities are also not new: [Gisin, Méthot and Scarani](https://arxiv.org/abs/quant-ph/0610175) proved tightness of a Magic Square inequality. Its intersection tests do not simply compare the two complete output labels. The earlier coloring construction and ordinary Magic Square facet do not supply a facet for the outcome-equality projection.

The contribution here is the displayed equality-only functional, the proof it is a facet of the appropriate projected local polytope, and the resulting counterexample to the stated strict-gap conjecture. We do not claim minimal input size, a solution to Gill's question about ordinary Bell facets, or an improved quantum device.

**Formal endpoint:** [Result.lean](Result.lean), theorem HLSmells.outcome_equality_facet_counterexample. The strengthened endpoint [FullResult.lean](FullResult.lean), theorem BellOrdinary.both_facet_exact_bounds, also includes the ordinary-facet result. See [README.md](README.md) for the pinned replay.

For the single self-contained comparison statement see [Challenge.lean](Challenge.lean) and the [solved endpoint](Solution.lean).
