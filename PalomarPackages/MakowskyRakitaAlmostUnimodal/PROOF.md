# Almost unimodality of the random-graph independence polynomial

## Exact source and novelty gate
Makowsky and Rakita, *Almost Unimodal and Real-Rooted Graph Polynomials*, European Journal of Combinatorics 107 (2023), 103637, arXiv:2102.00268v4, Definition 1.5, Problem 1.1 and Question 4.4: in G(n,1/2), does the probability of unimodality of the independence polynomial tend to one? This includes all coefficients indexed 0, ..., n (zeros after the independence number).
Source https://arxiv.org/html/2102.00268v4.
Related Galvin 2011/2012 arXiv:1206.3206 treats random **equibipartite** graphs, not ordinary G(n,p). Heilman arXiv:2006.04756 and JGT 2025 treats sparse G(n,d/n), leaving a small region near mode untreated. Later Brown–Cameron sector-root disproof does not settle unimodality. Multiple exact-name and broader clique/independent-set sequence searches as of 2026-12-02 found no prior complete solution of this precise Problem 1.1. No novelty guaranteed beyond these checks.

## Proof
Write X_k(G) for the number of independent k-subsets of a uniformly random labeled simple graph on n vertices (each unordered pair independently present with probability 1/2). Its expectation μ_k = C(n,k) 2^{-C(k,2)}. Choose integer r with 2^{5r} ≤ n < 2^{5r+5}, K=7r. Then r→∞ as n→∞.

1. Relative concentration for all 0≤k≤K. For independent uniform k-subsets A,B, let J=|A∩B|. Counting constrained *unordered edge pairs* exactly gives E X_k²/μ_k² = E_{A,B} 2^{C(J,2)}: joint absence constraints on A and B have size 2 C(k,2)−C(J,2), including coinciding pairs only once. Thus Var(X_k)/μ_k² ≤ Σ_{j=2}^k P(J≥j) 2^{C(j,2)}. (J=0,1 contribute zero, replacing probability J=j by J≥j only enlarges.) Fix A; union bound over its C(k,j) j-subsets C. For uniform k-subset B, P(C⊆B)=C(n−j,k−j)/C(n,k)=Π_{i<j}(k−i)/(n−i) ≤ (k/n)^j. Hence P(J≥j)≤(k²/n)^j. As j≤k≤7r, 2^{C(j,2)}≤(2^{4r})^j, giving q=49r²/2^r and relative variance ≤Σ_{j=2}^k q^j≤2q² once q≤1/2. Chebyshev with fixed ε=1/10 shows P(|X_k−μ_k|>μ_k/10)≤200q². Union over k≤K gives ≤200(K+1)q²=o(1).
2. Prefix unimodality: for k<K, R_k=μ_{k+1}/μ_k=(n−k)/(k+1)2^{-k}>0, R_{k+1}<R_k/2. On the simultaneous concentration event, R_k>11/9 forces X_{k+1}>X_k, and R_k<9/11 forces X_{k+1}<X_k. Since (11/9)/(9/11)=121/81<2, there is at most one intermediate adjacent comparison, arbitrary in direction (or equality). All earlier comparisons rise, all later fall; the prefix to K is unimodal.
3. Descending tail: if an independent K-subset A has K+1 distinct vertices B outside it with no edges from A to B, it realizes C(K,2)+K(K+1) absent unordered edge constraints, so union bound over ordered choices (not unordered duplicates) yields probability ≤ n^{2K+1}2^{-K(3K+1)/2}. For n<2^{5r+5}, K=7r, exponent in base 2 is <(-7r²+143r+10)/2≤−r for r≥50. Away from this bad event, every independent k-set S with k≥K has at most K common nonneighbors outside S: choose any K-subset of S; if S had K+1 extension vertices, those same vertices violate the K property. Double-counting pairs (S,v) with S independent size k and v outside S such that S∪{v} independent gives (k+1)X_{k+1}≤K X_k≤(k+1)X_k, so X_{k+1}≤X_k. This also handles X_k=0.
4. Combined bad probability ≤200(7r+1)(49r²/2^r)²+2^{-r}→0. Hence the full coefficient sequence is unimodal with probability tending to one. This answers Problem 1.1 affirmatively. No assumptions on independence of events for overlapping sets were used: all joint probabilities are counted from the exact union of absent edge constraints; the two union bounds need no mutual independence.

The November 26, 2026 Brown–Cameron stability/sector disproof by adamben04,
https://itsdavis.com/solved-conjectures/results/brown-cameron-stability/,
is compatible with the result proved here: its violations of log-concavity
occur near the largest independent-set sizes and do not give a coefficient
valley. Its own audit explicitly distinguishes Makowsky–Rakita Question 4.4.
The present result makes no claim of almost log-concavity or real-rootedness.

## Lean correspondence
Model.lean uses the actual type SimpleGraph (Fin n), in bijection with subsets
of all unordered non-loop vertex pairs. Uniform probability is a cardinal
ratio on this finite type. The count is the exact Mathlib indepSetFinset
cardinality. Probability.lean gives finite averaging and Chebyshev.
Overlap.lean proves the hypergeometric containment and union estimates.
Moments.lean derives exact first/second moments and concentration.
Tail.lean proves the tail union estimate and deterministic count descent.
Scalar.lean joins the concentration prefix to the descending tail.
ScaleArithmetic.lean supplies the integer parameter and limit arithmetic.
Solution.lean states the actual finite quantitative estimate and the source's
Tendsto probability-one assertion.
