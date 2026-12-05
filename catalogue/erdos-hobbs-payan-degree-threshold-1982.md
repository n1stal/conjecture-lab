# Improved degree thresholds for disjoint maximal independent sets

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For a nonempty finite simple graph of order N, pairwise-intersecting inclusion-maximal cliques force N⁴≤D⁷ where D bounds closed-neighborhood size. Thus minimum degree>N−N^(4/7) suffices for two disjoint inclusion-maximal independent sets, confirming the original qualitative prediction that exponent 1/2 is not sharp. There are explicit obstructions of order≥t¹³ and complementary closed-degree≤30t⁸, giving exponent at most 8/13. The exact optimal exponent and leading constant remain open; all-order interpolation and exponent existence are mathematical companions.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`037c0b129a8c2f293dbe8617d6365b7380daf46b`](https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-hobbs-payan-degree-threshold-1982/source/EHPLower.lean)
- [Paper (PDF)](../papers/erdos-hobbs-payan-degree-threshold-1982/paper.pdf) · [LaTeX source](../papers/erdos-hobbs-payan-degree-threshold-1982/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-hobbs-payan-degree-threshold-1982/STATEMENTS.md)

## Original source and attribution
- [Erdős–Hobbs–Payan, Disjoint cliques and disjoint maximal independent sets of vertices in graphs (1982), pp.60–61](https://www.renyi.hu/~p_erdos/1982-03.pdf#page=4)

## Statement and platform acknowledgements
- [Original source and credited prior work](https://www.renyi.hu/~p_erdos/1982-03.pdf#page=4) — Original statement and attribution. Erdős–Hobbs–Payan, Disjoint cliques and disjoint maximal independent sets of vertices in graphs (1982), pp.60–61; see manuscript bibliography and proof-package credits.

## Lean declarations

- `ErdosHobbsPayan1982.order_pow_four_le_degree_pow_seven`
- `ErdosHobbsPayan1982.has_disjoint_max_independent_of_degree`
- `ErdosHobbsPayan1982.degree_obstruction_family`
- `ErdosHobbsPayan1982.no_disjoint_max_independent_family`

## Cite this result

```bibtex
@misc{nistal2026erdoshobbspayandegreethreshold1982,
  author = {Nistal, Jaime},
  title = {{Improved degree thresholds for disjoint maximal independent sets}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b},
  note = {Conjecture Lab, source commit 037c0b129a8c2f293dbe8617d6365b7380daf46b; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
