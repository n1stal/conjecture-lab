# Jiang–Polyanskii Conjecture C is false

The full quantified conjecture in [Jiang and Polyanskii, arXiv:1708.02317v3](https://arxiv.org/abs/1708.02317v3) (Israel Journal of Mathematics 236, 2020, 393–421) fails at the explicit parameter
\[
\lambda=(4001-\sqrt{5})/2.
\]

For every bound on the order of proposed forbidden subgraphs, a connected finite simple graph has this exact second largest adjacency eigenvalue, yet every subgraph of bounded order has largest eigenvalue at most 100. No graph has spectral radius equal to this lambda, because its irrational larger algebraic conjugate would also be an adjacency eigenvalue. Thus the proposed multiplicity bound is zero, while the actual multiplicity is positive.

The entire proof is checked using Lean 4.36.0 and pinned Mathlib. It uses actual SimpleGraph objects, exact sorted Hermitian eigenvalues, exact finite uniform permutation counts, and elementary finite Cheeger and Hall arguments; no asymptotic random graph theorem is assumed.

- [PROOF.md](PROOF.md): full mathematical proof and related literature.
- [Challenge.lean](Challenge.lean): independent exact source-facing statement.
- [Solution.lean](Solution.lean): final theorem, with only standard permitted axioms.
- [formalization.yaml](formalization.yaml): source and proof fidelity, including precise finite/infinite order convention.
- [MODULES.txt](MODULES.txt): topological verification order.
- The companion OrderFidelity module proves that the natural quotient is exactly equivalent to the source's real-valued bound for finite spectral-radius order, and zero for infinite order.

Selected theorem: `JiangPolyanskii.jiang_polyanskii_conjecture_C_false : ¬JiangPolyanskii.ConjectureC`.

Research directed by Jaime Nistal; AI-assisted discovery, independent proof audits and formalization used OpenAI Codex/Dot. Related prior graph-lift research by Carl Schildkraut (arXiv:2302.12230) and the prior resolution of the separate equiangular-lines conjecture by Jiang–Tidor–Yao–Zhang–Zhao (arXiv:1907.12466) are credited. This is not a claim that the latter equiangular-lines result is false.
