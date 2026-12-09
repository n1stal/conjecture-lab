# No strongly sedentary connected cubic family; quadratic density obstruction

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## Exact original scope and primary sources

Chris Godsil, *Problems with Continuous Quantum Walks*, CIRM 2020, slide 43:
https://www.cirm-math.fr/RepOrga/2161/Slides/godsil.pdf#page=43
and author's copy https://www.math.uwaterloo.ca/~cgodsil/pdfs/walk-probs.pdf#page=43 .
The question explicitly asks whether a sedentary family of connected cubic graphs exists. The preceding definition uses return probability at least (1-c/n), at every time, uniformly throughout an unbounded family.

Gabriel Coutinho and Chris Godsil, *Graph Spectra and Continuous Quantum Walks*, March 7, 2021 course book, §18.1, Q18.1.8 (printed p334):
https://www.math.uwaterloo.ca/~cgodsil/quagmire/Fields24/pdfs/GrfSpc3.pdf .
The same question follows the definition of a sedentary sequence of rooted graphs with uniform amplitude lower bound (1-c/n) for every t, all but finitely many graphs, then the definition for whole graphs (all roots). Families are understood to have orders tending to infinity. We resolve both literal definitions negatively; in fact a bounded-degree family cannot meet either even at a selected nonisolated root of each graph.

## Exact theorem

Let X be a finite simple graph on n vertices, with nonzero ordinary adjacency matrix A. Write ρ for its adjacency spectral radius, L for the difference between its largest and smallest adjacency eigenvalues, m for its number of edges, Δ for its maximum degree, and d(v) for its degree at v. Put U(t)=exp(itA) (the opposite sign convention gives the same result). Then L,ρ>0, and simultaneously at every vertex v,
[
 1-|U(π/L)_{vv}|^2 ≥ \frac{4d(v)}{L^2} ≥ \frac{d(v)}{ρ^2}.
]
The second bound also holds at the common explicit time t=π/(2ρ).

Consequences:

1. Every connected cubic graph has ρ=3, and at the fixed time π/6 every vertex has return probability at most 2/3, hence return amplitude at most √(2/3). Therefore no sequence of connected cubic graphs of unbounded order is sedentary in the original sense.
2. For any sequence of connected nontrivial graphs, if the return amplitude at every vertex is uniformly at least 1-c/n at every time for a constant c>0, then
[
 Δ ≥ \frac{n}{2c},\qquad
 m ≥ \frac{nΔ}{4c} ≥ \frac{n^2}{8c^2}.
]
In particular any such entire sedentary family has linear maximum degree and quadratic edge count. This forbids every sparse whole-graph family, not just bounded-degree families.
3. If the original probability condition is used instead, Δ≥ n/c and m≥ nΔ/(2c)≥ n^2/(2c^2).
4. At any selected nonisolated vertex in a graph sequence of uniformly bounded degree D, the bound gives return probability at most 1-1/D^2 at a graph-dependent time (or at a common time π/(2D)). Thus even choosing the roots cannot yield the original strong near-one sedentariness.

## Proof

Let θ_j be the distinct adjacency eigenvalues, E_j their orthogonal projectors, and p_j=(E_j)_{vv} the spectral weights at v. These are nonnegative and sum to one. Since A is loopless and unweighted,
[
\sum_j p_jθ_j=A_{vv}=0,\qquad
\sum_j p_jθ_j^2=(A^2)_{vv}=d(v).
]
The spectral theorem yields
[
1-|U(t)_{vv}|^2
=\sum_{i,j}p_ip_j(1-\cos(t(θ_i-θ_j))).
]
For |x|≤π, concavity of sin on [0,π/2] gives
[
1-\cos x=2\sin^2(x/2)\ge 2x^2/π^2.
]
At t=π/L every phase difference has magnitude at most π. Therefore
[
1-|U(t)_{vv}|^2\ge\frac{2}{L^2}\sum_{i,j}p_ip_j(θ_i-θ_j)^2
=\frac{4}{L^2}\left(\sum_i p_iθ_i^2-(\sum_i p_iθ_i)^2\right)
=\frac{4d(v)}{L^2}.
]
Since L≤2ρ, this implies the stated spectral-radius bound. The same calculation at t=π/(2ρ) works directly, and at t=π/(2D) when ρ≤D.

For cubic graphs the all-ones vector is an eigenvector with eigenvalue 3; the absolute value of any adjacency eigenvalue is at most the maximum degree (take a maximum-magnitude coordinate of an eigenvector). Hence ρ=3 and d(v)=3, giving the claimed fixed-time obstruction.

For the whole-graph amplitude condition, at the maximum-degree vertex the radius bound implies
[
\Delta/\rho^2\le 1-|U(t)_{vv}|^2
\le 2(1-|U(t)_{vv}|)\le 2c/n.
]
By ρ≤Δ and ρ^2≤tr(A^2)=2m, this implies Δ≥ n/(2c) and m≥nΔ/(4c). For the probability condition omit the factor 2. No division by zero occurs since the graph has an edge; c=0 is immediately impossible. The finitely many exceptional orders in a sequence do not affect the density conclusion. QED.

The spectral calculation actually proves the general self-adjoint operator statement: for a unit state ψ and spectral spread L>0, the survival probability loss at time π/L is at least 4 Var_ψ(H)/L^2. The coefficient is sharp for spectral measures on exactly the two spectral endpoints. For graphs, K_n has L=n, nonzero weights only at n-1 and -1, and equality at that time. K_n also has return amplitude always at least 1-2/n, showing that the quadratic density order is attained by strong sedentary families. The complete graph probability bound uses c=4.

## Prior work and terminology

Credit Chris Godsil, *Sedentary quantum walks*, Linear Algebra and its Applications 614 (2021), 356–375, preprint https://arxiv.org/abs/1710.11192 . Lemma 8.1 already provides the exact underlying spectral probability matrix expansion. The elementary chord inequality and spectral variance estimate are not asserted as new general quantum inequalities; the contribution is the direct full negative resolution of the explicitly posed original cubic-family question and its stronger graph-density consequence.

Distinguish the original family condition from a positive constant lower bound (a single C-sedentary vertex), e.g. Hermie Monterde, *Sedentariness in quantum walks*, https://arxiv.org/abs/2303.06297, and *Sedentary quantum walks on bipartite and planar graphs*, https://arxiv.org/abs/2601.18964. Bounded-degree graphs and sparse graphs can have vertices with a positive time-uniform return amplitude bounded away from zero, without satisfying the near-one original family condition; this proof does not contradict these results or classify those weaker notions.

Primary full-text searches of Godsil 1710.11192, Monterde 2303.06297 and 2601.18964v2 for cubic/family upper-bound/spectral-radius arguments did not find the literal cubic-family resolution or density consequence. Search of exact question and title, Conjectures.io, Palomar, LTS, TrureTuring, EvidencePress and December 2026 LAIF arXiv2612.01141 did not find an exact prior answer. Prior-art absence is provisional, especially since the proof is elementary and may be implicit. Original scope is explicit, independent of novelty of the elementary underlying survival inequality. No external publication or native compilation performed in preparing this note.