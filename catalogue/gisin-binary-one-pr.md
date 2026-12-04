# Complete binary-measurement one-PR classification of pure bipartite states

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every finite-dimensional bipartite pure state, all binary local projective-measurement statistics can be simulated with at most one PR box and classical shared randomness without communication only if the state is product or maximally entangled of Schmidt rank two. The negative classification for arbitrary unequal positive Schmidt amplitudes and uniform rank≥3 is verified on actual complex projective measurements and Born tables, with finite 169-ray certificate and fresh strict 23-module replay. Known positive cases are credited, not newly formalized. Prior Ramanathan three-output qutrit and generalized KS and Vértesi–Bene one-bit results credited. Mixed states, arbitrary quantum shared resources, communication, and unrestricted two PR boxes excluded from scope.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`c031bc315bb9dfb7b155d857d6e9caeece436442`](https://github.com/n1stal/conjecture-lab/tree/c031bc315bb9dfb7b155d857d6e9caeece436442)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/c031bc315bb9dfb7b155d857d6e9caeece436442/research/gisin-binary-one-pr/lean/BinaryClassification.lean)
- [Paper (PDF)](../papers/gisin-binary-one-pr/paper.pdf) · [LaTeX source](../papers/gisin-binary-one-pr/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/c031bc315bb9dfb7b155d857d6e9caeece436442/research/gisin-binary-one-pr/PROOF.md)

## Original source and attribution
- [Gisin 2007 §III.3 Q2, all-rank binary generalization; prior Ramanathan arXiv:2402.09186v2 Appendix D](https://arxiv.org/abs/quant-ph/0702021v2)

## Statement and platform acknowledgements
- [Nicolas Gisin](https://arxiv.org/abs/quant-ph/0702021v2) — Original 2007 Q2. General binary all-pure result extends original Q2; unrestricted Q3 open.
- [Ravishankar Ramanathan](https://arxiv.org/abs/2402.09186v2) — Prior half-integral generalized KS and three-output qutrit one-PR obstruction. No first unrestricted qutrit no-go claimed. Binary tests and all-pure classification are the stronger new scope.
- [Cerf–Gisin–Massar–Popescu](https://doi.org/10.1103/PhysRevLett.94.220403) — Known positive maximally entangled qubit case. Known positive direction not new or separately Lean-verified.
- [Vértesi–Bene](https://arxiv.org/abs/0904.1390v2) — Prior four-dimensional one-bit obstruction. Separate restricted communication model credited.

## Related proofs of the same original problem
- [Combined problem record](problems/gisin-one-pr-classification.md)

## Lean declarations

- `BinaryOnePR.pure_binary_one_PR_negative`

## Cite this result

```bibtex
@misc{nistal2026gisinbinaryonepr,
  author = {Nistal, Jaime},
  title = {{Complete binary-measurement one-PR classification of pure bipartite states}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/c031bc315bb9dfb7b155d857d6e9caeece436442},
  note = {Conjecture Lab, source commit c031bc315bb9dfb7b155d857d6e9caeece436442; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
