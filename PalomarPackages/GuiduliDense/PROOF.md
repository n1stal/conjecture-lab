# Quadratic-density counterexamples to the modified Guiduli conjecture

Jaime Nistal, with Codex (OpenAI).

## Source and claim

The survey of Lele Liu and Bo Ning, [*Unsolved Problems in Spectral Graph Theory*, arXiv:2305.10290v3, Section 11, Conjecture 12](https://arxiv.org/html/2305.10290v3#S11), asks whether a connected spectral-radius minimizer with prescribed order and size is r-colorable when its edge count grows at least as a positive power of its order. Here r is determined by e(T_{n,r-1}) < m ≤ e(T_{n,r}), for the usual Turán graphs. The authors describe this as a modified version of Guiduli's Conjecture 5.8; they already report that the original is false for small m. Our result addresses the dense modification, including the meaningful endpoint α=2. (An exponent α>2 gives an empty asymptotic hypothesis for simple graphs.)

**Theorem.** For every positive odd integer q, put n=5q and m=5q². There exists a connected graph of order n and size m whose adjacency spectral radius is 2q, and every graph of order n and size m has spectral radius at least 2q. Moreover, every bipartite graph of that order and size has spectral radius *strictly* greater than 2q.

Consequently m=n²/5, and 0<m≤floor(n²/4). The Turán interval in the source has r=2. The conjecture is false for arbitrarily large, quadratically dense instances. In fact no minimizer can be bipartite, even if the conjecture is weakened to ask for the existence of an r-colorable minimizer.

## Proof

Let G_q have vertex set Z/5Z × {1,...,q}. Vertices (i,a) and (j,b) are adjacent exactly when j=i+1 or j=i−1 modulo 5. This is the uniform independent-set blowup of the five-cycle. It is a finite simple graph, and q>0 ensures connectedness: travel along the cycle, choosing the desired second coordinate on the final step.

Every vertex has precisely 2q neighbors, q in each adjacent part. Thus n=5q and by handshaking m=n(2q)/2=5q². The all-ones vector is an adjacency eigenvector of eigenvalue 2q. For any real vector x, the inequality 2x_u x_v≤x_u²+x_v², summed over unordered edges, gives

    xᵀ A(G_q) x ≤ Σ_v deg(v) x_v² = 2q ||x||².

Consequently its largest adjacency eigenvalue, and hence spectral radius, is 2q. For any graph H on n vertices and m edges, the all-ones Rayleigh quotient gives λ(H)≥2m/n=2q. This proves global minimality, without a connectedness assumption on H.

We next show that equality forces regularity. Write d=2q and fix a vertex v of H. Substitute the vector x=1+t e_v into the Rayleigh upper bound at λ(H)=d, where e_v is the coordinate unit vector. The graph is loopless, so

    2m + 2t deg_H(v) ≤ d(n+2t+t²).

Because 2m=dn, we obtain 2t(deg_H(v)−d)≤dt² for every real t. Set t=(deg_H(v)−d)/d, which is defined since d>0. It follows that d t²≤0, so t=0. Therefore every vertex of H has degree d.

Finally, a positive-degree regular bipartite graph has equally large two color classes: every edge contributes one incidence to each class, so d|A|=d|B|. Hence its total order is even. But 5q is odd by hypothesis. Thus no bipartite graph H can attain λ(H)=2q. The strict conclusion follows.

As odd q tends to infinity, the density m/n²=1/5 is fixed. This produces counterexamples for every nonvacuous exponent 0<α≤2 in the source.

## Mechanical verification

`Guiduli.dense_family` proves the full explicit theorem above using actual finite Mathlib simple graphs and exact Rayleigh inequalities. `Guiduli.unbounded_counterexamples` quantifies arbitrary lower bounds on the graph order and proves the exact Turán interval and density identities. Both use only the standard axioms propext, Classical.choice and Quot.sound. Neither assumes spectral extremality, regularity of the competitors, a graph enumeration result, nor the conjecture itself.

The adjacency matrix of a finite simple graph is symmetric and nonnegative. Its spectral radius is its largest real eigenvalue: for every x, |xᵀAx|≤|x|ᵀA|x|, with |x| componentwise, and the real symmetric spectral theorem gives the variational characterization. In the formal development the eigenvector and universal Rayleigh upper bound are explicit; their equivalence to the ordinary matrix largest eigenvalue is this standard elementary spectral fact.

## Provenance

The original conjecture is due to Barry Guiduli (PhD thesis, 1996, Conjecture 5.8). The present claim concerns Liu and Ning's subsequent dense modification, not novelty of the already-known small-edge counterexamples. Searches for the exact modified conjecture and dense regular counterexamples found no earlier resolution; this is an elementary observation and its priority cannot be guaranteed without wider human review. Results on Guiduli's *other* spectral extremal conjectures are not the same statement.
