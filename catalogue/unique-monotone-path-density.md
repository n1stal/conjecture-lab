# Mehrabian–Mitsche–Prałat unique-monotone-path density conjecture is false

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** A graph on 18 vertices admits symmetric edge labels with at most one nondecreasing path between each ordered pair, yet has 36 edges rather than the conjectured binary-popcount upper bound of 35. The cyclic construction proves a linear gap of at least n/18 along n=18·2^t.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`aad5377a86642bd62601f837ec6e0b0b48ca1b8d`](https://github.com/n1stal/conjecture-lab/tree/aad5377a86642bd62601f837ec6e0b0b48ca1b8d)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/aad5377a86642bd62601f837ec6e0b0b48ca1b8d/PalomarPackages/UniquePathLabelDensity/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/aad5377a86642bd62601f837ec6e0b0b48ca1b8d/PalomarPackages/UniquePathLabelDensity/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46903159281)

## Original source and attribution
- [Section 3, f(n)=b(n)](https://arxiv.org/abs/1211.2641v1)

## Lean declarations

- `UniquePathLabel.not_popcount_upper`
- `UniquePathLabel.cyclic_unbounded_gap`
- `UniquePathLabel.cyclic_linear_gap`

## Cite this result

```bibtex
@misc{nistal2026uniquemonotonepathdensity,
  author = {Nistal, Jaime},
  title = {{Mehrabian–Mitsche–Prałat unique-monotone-path density conjecture is false}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/aad5377a86642bd62601f837ec6e0b0b48ca1b8d},
  note = {Conjecture Lab, source commit aad5377a86642bd62601f837ec6e0b0b48ca1b8d; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
