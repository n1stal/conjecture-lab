# Exact Rényi-index classification for sorted Schmidt-reference permutations

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Full counterexample to Liu–Cui broad universal Rényi-reference-basis optimality (Eq.6), and exact classification within paired computational-basis permutations: the sorted nonnegative Schmidt amplitudes universally minimize actual stabilizer Rényi entropy exactly at integer orders α≥2. Every other positive order, including Shannon α=1, has a strict actual normalized full-support physical counterexample. Explicit rational α=5/2 witness, with exact real proof of all excluded orders. Actual tensor Pauli and normalized kets; 22 fresh isolated strict modules all byte-identical, only standard axioms and independent raw source audit. The narrower Sierant unrestricted local-unitary α=2 conjecture remains open; no claim of unrestricted integer optimality.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`7dca1f9cd67dd76c19b86631da162b494a3bd705`](https://github.com/n1stal/conjecture-lab/tree/7dca1f9cd67dd76c19b86631da162b494a3bd705)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/7dca1f9cd67dd76c19b86631da162b494a3bd705/research/schmidt-reference-renyi/lean/AllIndices.lean)
- [Paper (PDF)](../papers/schmidt-reference-renyi/paper.pdf) · [LaTeX source](../papers/schmidt-reference-renyi/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/7dca1f9cd67dd76c19b86631da162b494a3bd705/research/schmidt-reference-renyi/README.md)

## Original source and attribution
- [Liu–Cui arXiv:2607.10714v2 Eq.6 and general Rényi evidence; Sierant2609.13106v2 §VIII.2 higher-index question](https://arxiv.org/abs/2607.10714v2)

## Statement and platform acknowledgements
- [Liu and Cui](https://arxiv.org/abs/2607.10714v2) — Original broad reference-basis optimality equation. Equation 6, general Rényi-index evidence.
- [Sierant](https://arxiv.org/abs/2609.13106v2) — Higher Rényi-index question and narrower central α=2 conjecture. The unrestricted α=2 problem remains open.
- [Cao et al.](https://arxiv.org/abs/2403.07056v4) — Prior α=2 computational basis sorting. Theorem 4 and Appendix D.1; credited and generalized only within paired permutations.
- [Green–Ruzsa and Rains](https://arxiv.org/abs/math/0303244) — Prior Fourier-majorant mechanisms. Prior non-even-exponent majorant failure credited in mathematical manuscript.

## External citations received
- [Dimension-independent estimates for nonlocal stabilizer entropy at Schmidt rank seven, Heming Xiao](https://zenodo.org/records/25129492/files/rank7_supplement.pdf#page=35) (verified 2026-12-29). pp. 35–36 · [14]. Credits the ordering result for computational labels and distinguishes its scope. [Catalogue record](https://conjectures.nist.al/results/schmidt-reference-renyi/).
- [Marginal XOR-Convolution Domination and One-Sided Schmidt Optimality at Every Integer Rényi Order, Ximing Wang](https://github.com/vexpaer/justsomepaper/blob/6e8c610c9cb57b97cf269861a9041a53df14efc6/papers/e27-nonlocal-magic-constant/integer-renyi-one-sided/paper.tex#L127) (verified 2026-12-29). paper.tex · lines 127, 161. Credits the earlier integer-order result and the argument behind it, excluding those claims from the new contribution. [Catalogue record](https://conjectures.nist.al/results/schmidt-reference-renyi/).

## Lean declarations

- `E27.actual_cb_order_iff`
- `E27.excluded_order_counterexample`
- `E27.explicit_fifth_counterexample`
- `E27.fifth_physical_counterexample`
- `E27.shannon_physical_counterexample`

## Cite this result

```bibtex
@misc{nistal2026schmidtreferencerenyi,
  author = {Nistal, Jaime},
  title = {{Exact Rényi-index classification for sorted Schmidt-reference permutations}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/7dca1f9cd67dd76c19b86631da162b494a3bd705},
  note = {Conjecture Lab, source commit 7dca1f9cd67dd76c19b86631da162b494a3bd705; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
