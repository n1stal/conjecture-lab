# An explicit counterexample to the proposed lower bound for interval polynomial lemniscates

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every integer m≥61, there is an actual monic complex polynomial of degree m⁷ with all roots in [−2,2] whose strict unit lemniscate has planar area at most (256π⁵+1440)/m⁸. Consequently for every c>0 and N there is an actual degree n≥N interval-root polynomial with strict lemniscate area<c/n, refuting Remark 4.2. Theorem 4.1 and Remark 4.4 for the unmodified Chebyshev sequence are not refuted. No exact all-degree order or optimal constant is claimed.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`a617fb8baa9c7025b00a22921a7f5959b1f89f1f`](https://github.com/n1stal/conjecture-lab/tree/a617fb8baa9c7025b00a22921a7f5959b1f89f1f)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/a617fb8baa9c7025b00a22921a7f5959b1f89f1f/research/ghra-interval-lemniscate-area/source/IntervalFinal.lean)
- [Paper (PDF)](../papers/ghra-interval-lemniscate-area/paper.pdf) · [LaTeX source](../papers/ghra-interval-lemniscate-area/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/a617fb8baa9c7025b00a22921a7f5959b1f89f1f/research/ghra-interval-lemniscate-area/STATEMENTS.md)

## Original source and attribution
- [Ghosh–Ramachandran, A note on the Erdős minimal area problem (2026), §4 Remark 4.2 p.10](https://arxiv.org/pdf/2604.03036v3#page=10)

## Statement and platform acknowledgements
- [Original source and credited prior work](https://arxiv.org/pdf/2604.03036v3#page=10) — Original statement and attribution. Ghosh–Ramachandran, A note on the Erdős minimal area problem (2026), §4 Remark 4.2 p.10; see manuscript bibliography and proof-package credits.

## Lean declarations

- `GhRaInterval2026.intervalMinimum_subsequence`
- `GhRaInterval2026.interval_counterexamples_arbitrarily_large`
- `GhRaInterval2026.ghosh_ramachandran_remark42_false`

## Cite this result

```bibtex
@misc{nistal2026ghraintervallemniscatearea,
  author = {Nistal, Jaime},
  title = {{An explicit counterexample to the proposed lower bound for interval polynomial lemniscates}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/a617fb8baa9c7025b00a22921a7f5959b1f89f1f},
  note = {Conjecture Lab, source commit a617fb8baa9c7025b00a22921a7f5959b1f89f1f; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
