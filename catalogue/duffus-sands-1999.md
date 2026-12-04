# Duffus–Sands: exact exponential inequality for distributive lattices

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Full answers to both explicit final problems of Duffus–Sands (1999), p.98. For every real c>1 there is a cardinality threshold above which the exponential join-irreducible upper-interval inequality holds for every finite distributive lattice. The exact best base for all finite distributive lattices is c*=q*², where q*>1 is the unique root 3q^8−4q^7+1=0 (approximately 1.615918); the original nine-element witness gives the matching lower obstruction. Actual finite distributive lattices, SupIrred and Birkhoff representation; 14 fresh isolated strict module invocations all byte-identical, standard axioms only, independently audited. No claim for arbitrary lattices or the unrestricted Frankl conjecture.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`b2a017a46a996a4df8485e2711d8e4bac2d78e34`](https://github.com/n1stal/conjecture-lab/tree/b2a017a46a996a4df8485e2711d8e4bac2d78e34)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/b2a017a46a996a4df8485e2711d8e4bac2d78e34/research/duffus-sands-1999/lean/DuffusSandsSharpLattice.lean)
- [Paper (PDF)](../papers/duffus-sands-1999/paper.pdf) · [LaTeX source](../papers/duffus-sands-1999/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/b2a017a46a996a4df8485e2711d8e4bac2d78e34/research/duffus-sands-1999/README.md)

## Original source and attribution
- [Duffus and Sands, Discrete Mathematics 201 (1999), 89–99, p.98, final two questions after equation (7)](https://doi.org/10.1016/S0012-365X(98)00313-6)

## Statement and platform acknowledgements
- [Dwight Duffus and Bill Sands](https://doi.org/10.1016/S0012-365X(98)00313-6) — Original two 1999 problems, inequality and exact lower obstruction. Page 98; the prior c=4 result and nine-element lower example are credited.

## Lean declarations

- `DuffusSands.duffus_sands_eventual`
- `DuffusSands.duffus_sands_optimal_iff`
- `DuffusSands.duffus_sands_sharp`
- `DuffusSands.witness_base_iff`

## Cite this result

```bibtex
@misc{nistal2026duffussands1999,
  author = {Nistal, Jaime},
  title = {{Duffus–Sands: exact exponential inequality for distributive lattices}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/b2a017a46a996a4df8485e2711d8e4bac2d78e34},
  note = {Conjecture Lab, source commit b2a017a46a996a4df8485e2711d8e4bac2d78e34; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
