# All coordinate orientations in one component of a dense Boolean cube

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For all integers 1≤k<n, deleting fewer than 2^(n−k) vertices of the actual Boolean n-cube leaves a single ordinary connected component containing a complete k-face in every coordinate orientation. Full first 2017 Karpas conjecture; sharp threshold, signed Clifford norm confinement and simultaneous rational generic specialization. Six strict Lean modules, fresh byte-identical replay and two independent mathematical audits. Stronger facet-connectivity second conjecture remains open.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`074b8add7db06a9716ac709674bda0e5dfc64436`](https://github.com/n1stal/conjecture-lab/tree/074b8add7db06a9716ac709674bda0e5dfc64436)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/074b8add7db06a9716ac709674bda0e5dfc64436/research/karpas-kotlov-hypercube/lean/KotlovFinal.lean)
- [Paper (PDF)](../papers/karpas-kotlov-hypercube/paper.pdf) · [LaTeX source](../papers/karpas-kotlov-hypercube/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/074b8add7db06a9716ac709674bda0e5dfc64436/research/karpas-kotlov-hypercube/PROOF-AND-PROVENANCE.md)

## Original source and attribution
- [Ilan Karpas, 13 November 2017, Conjecture 1 generalizing Kotlov](https://mathoverflow.net/questions/285963)

## Statement and platform acknowledgements
- [Ilan Karpas](https://mathoverflow.net/questions/285963) — Original 2017 conjecture. First conjecture only; stronger facet connectivity remains open.
- [A. Kotlov](https://doi.org/10.1006/eujc.1999.0362) — Bulky subgraphs of the hypercube. Original theorem generalized by Karpas.
- [H. Huang](https://doi.org/10.4007/annals.2019.190.3.6) — Signed hypercube spectral method. Prior signed coordinate construction, sensitivity conjecture.
- [D. V. Mathews](https://arxiv.org/abs/1907.12357) — Prior Clifford-algebra interpretation. Prior Clifford interpretation explicitly credited.
- [R. Karasev](https://arxiv.org/abs/1907.11175) — Prior exterior-algebra interpretation. Prior alternative proof of Huang credited.

## Earlier verified versions
- Independent hosted mechanical comparison of the full first Karpas conjecture: [proof](https://github.com/n1stal/conjecture-lab/blob/a3d14bc012a250939a7d755cd928cf77a3d48089/PalomarPackages/KarpasKotlov/PROOF-AND-PROVENANCE.md) · [hosted check](https://github.com/n1stal/conjecture-lab/actions/runs/47264080907)

## Lean declarations

- `KotlovOrientation.karpas_first_kotlov_generalization`

## Cite this result

```bibtex
@misc{nistal2026karpaskotlovhypercube,
  author = {Nistal, Jaime},
  title = {{All coordinate orientations in one component of a dense Boolean cube}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/074b8add7db06a9716ac709674bda0e5dfc64436},
  note = {Conjecture Lab, source commit 074b8add7db06a9716ac709674bda0e5dfc64436; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
