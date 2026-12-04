# Exact parity-unanimous Bell hierarchy for every number of parties and outputs

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For the actual parity-unanimous Bell functional of Faleiro et al. Eq. (11), exact full-subset nonsignalling maximum is 2 for even N≥2, 0 for odd N and binary outputs, and 2^N/(2^(N−1)+binom(N−1,(N−1)/2)) for odd N≥3 and k≥3 outputs. In the odd case the classical maximum is 1, an actual normalized tensor qutrit reflection experiment violates it, and every actual finite-dimensional complex commuting-PVM quantum strategy has an explicit uniform positive deficit from the nonsignalling maximum. Full 17-module strict fresh replay with standard axioms and independent actual-model audit. Arbitrary finite POVM/mixed reduction and sharper constant are mathematical bridges; exact quantum optimum, source qutrit optimal-dimension conjecture and Gill lower conjecture remain open. Grouped companion, not an additional conjecture disproof count.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`be1a1661d1abc7da253e8d893696f280b68d9c7a`](https://github.com/n1stal/conjecture-lab/tree/be1a1661d1abc7da253e8d893696f280b68d9c7a)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/be1a1661d1abc7da253e8d893696f280b68d9c7a/research/unanimous-bell-hierarchy/lean/UnanimousSolution.lean)
- [Paper (PDF)](../papers/unanimous-bell-hierarchy/paper.pdf) · [LaTeX source](../papers/unanimous-bell-hierarchy/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/be1a1661d1abc7da253e8d893696f280b68d9c7a/research/unanimous-bell-hierarchy/README.md)

## Original source and attribution
- [Faleiro et al., Eq. (11), parity-unanimous Bell functional; separate qutrit optimum remains open](https://arxiv.org/html/2603.17030v2)

## Statement and platform acknowledgements
- [Faleiro, Hirsch, Zambrini Cruzeiro and Gisin](https://arxiv.org/html/2603.17030v2) — Original parity-unanimous Bell functional and conjectures. Eq. (11), numerical even-party bound and prior qutrit reflection strategy credited; qutrit quantum optimum is not claimed.

## Related proofs of the same original problem
- [Combined problem record](problems/outcome-equality-facet-group.md)

## Lean declarations

- `UnanimousNS.unanimous_ns_complete`
- `UnanimousNS.unanimous_odd_complete`
- `UnanimousNS.local_mixture_odd_upper`
- `UnanimousNS.complex_quantum_gap`

## Cite this result

```bibtex
@misc{nistal2026unanimousbellhierarchy,
  author = {Nistal, Jaime},
  title = {{Exact parity-unanimous Bell hierarchy for every number of parties and outputs}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/be1a1661d1abc7da253e8d893696f280b68d9c7a},
  note = {Conjecture Lab, source commit be1a1661d1abc7da253e8d893696f280b68d9c7a; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
