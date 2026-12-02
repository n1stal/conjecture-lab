# Stanley–Zanello’s 2017 Gaussian-polynomial unimodality conjecture

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every fixed k≥5 and all sufficiently large m uniformly over all allowed comparator b, the exact centered Gaussian-polynomial difference is nonnegative and unimodal if and only if the specified shift-one exception does not hold. This resolves original asymptotic Conjecture 1.1(iv), not every separate 1998 finite-parameter conjecture. Prior k=5,6,7 credited.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`fd342d82b13372a41d92fd246e77983bcb55b44f`](https://github.com/n1stal/conjecture-lab/tree/fd342d82b13372a41d92fd246e77983bcb55b44f)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/fd342d82b13372a41d92fd246e77983bcb55b44f/PalomarPackages/StanleyZanello/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/fd342d82b13372a41d92fd246e77983bcb55b44f/PalomarPackages/StanleyZanello/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46811369967)

## Original source and attribution
- [Conjecture 1.1(iv), published p.112](https://doi.org/10.4310/JOC.2020.v11.n1.a5)

## Statement and platform acknowledgements
- [Reiner and Stanton](https://doi.org/10.1023/A:1008623312887) — 1998 motivating conjecture. The present result proves the exact later generalization, not a different finite regime.
- [Koutschan, Uncu and Wong](https://arxiv.org/abs/2302.04067v2) — Previously verified widths k=6,7. Earlier partial results credited. The new proof is uniform for every k≥5.

## Lean declarations

- `SZ.conjecture_1_1_iv`

## Cite this result

```bibtex
@misc{nistal2026stanleyzanellounimodality,
  author = {Nistal, Jaime},
  title = {{Stanley–Zanello’s 2017 Gaussian-polynomial unimodality conjecture}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/fd342d82b13372a41d92fd246e77983bcb55b44f},
  note = {Conjecture Lab, source commit fd342d82b13372a41d92fd246e77983bcb55b44f; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
