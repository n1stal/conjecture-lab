# The capacity-one conjecture for components of polynomial lemniscates

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every nonempty compact K of original logarithmic-energy capacity one, C_n(K)/n tends to 1, where C_n is the maximal number of connected components of the open unit lemniscate of an actual monic degree-n polynomial whose zeros lie in K. This settles the capacity-one asymptotic conjecture for arbitrary compact sets. The exact-n variant is a separate question. A later Lean proof verifies the general variational formula at level one. Arbitrary exponential levels and spatial recovery remain outside these formal results.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`ac79cc02548ce3cdf568b87490edb37c36b0c483`](https://github.com/n1stal/conjecture-lab/tree/ac79cc02548ce3cdf568b87490edb37c36b0c483)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/ac79cc02548ce3cdf568b87490edb37c36b0c483/research/ghra-capacity-one/source/GHRAOneFinal.lean)
- [Paper (PDF)](../papers/ghra-capacity-one/paper.pdf) · [LaTeX source](../papers/ghra-capacity-one/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/ac79cc02548ce3cdf568b87490edb37c36b0c483/research/ghra-capacity-one/STATEMENTS.md)

## Original source and attribution
- [Ghosh–Ramachandran §2.1.1 (arXiv 2312.13673; JMAA 2024), stemming from EHP1958 Problem 6](https://arxiv.org/abs/2312.13673)

## Statement and platform acknowledgements
- [Subhajit Ghosh and K. Ramachandran](https://arxiv.org/abs/2312.13673) — Authors of the arbitrary-compact capacity-one conjecture. Section 2.1.1; prior set-dependent gap and special cases credited.
- [Paul Erdős, Fritz Herzog and George Piranian](https://users.renyi.hu/~p_erdos/1958-05.pdf) — Historical problem. 1958 Problem 6, printed p.139; the exact-degree variant is distinct.

## Lean declarations

- `GHRAOne.capacityOne_many_components`
- `GHRAOne.capacityOne_component_ratio`
- `GHRAOne.original_capacityOne_component_ratio`

## Cite this result

```bibtex
@misc{nistal2026ghracapacityone,
  author = {Nistal, Jaime},
  title = {{The capacity-one conjecture for components of polynomial lemniscates}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/ac79cc02548ce3cdf568b87490edb37c36b0c483},
  note = {Conjecture Lab, source commit ac79cc02548ce3cdf568b87490edb37c36b0c483; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
