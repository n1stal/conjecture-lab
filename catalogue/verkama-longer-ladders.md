# Sharp inversion bounds excluding arbitrary induced Cartesian ladders

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every rung length r≥3, a 2-connected inversion graph excluding induced P_r □ K₂ has at least ((3r−2)/(2r−2))n−3 inversions, with equality families for all r and positive block counts. The previously established r=3 theorem and reused geometry are credited.

**Status:** Production mechanical verification passed; awaiting editorial review.
A registry listing is not independent human peer review.

**Immutable source:** [`3a08462a77c0a58c0624d533a3c176eac1d8c208`](https://github.com/n1stal/conjecture-lab/tree/3a08462a77c0a58c0624d533a3c176eac1d8c208)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/3a08462a77c0a58c0624d533a3c176eac1d8c208/PalomarPackages/VerkamaLadder/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/3a08462a77c0a58c0624d533a3c176eac1d8c208/PalomarPackages/VerkamaLadder/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46806717391)

## Original source and attribution
- [Section 6, longer-ladder direction following Conjecture 6.2](https://arxiv.org/html/2611.17237v1#S6)

## Statement and platform acknowledgements
- [The Omega Institute / trureturing](https://www.trureturing.org/research/verkama-2026-conjecture-62/) — Prior r=3 proof and reused Apache-2.0 geometry modules. The new arbitrary-r theorem and sharpness extend the earlier result; no novelty claim for r=3.

## Lean declarations

- `VerkamaGeneral.result`
- `VerkamaGeneral.sharpness`

## Cite this result

```bibtex
@misc{nistal2026verkamalongerladders,
  author = {Nistal, Jaime},
  title = {{Sharp inversion bounds excluding arbitrary induced Cartesian ladders}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/3a08462a77c0a58c0624d533a3c176eac1d8c208},
  note = {Conjecture Lab, source commit 3a08462a77c0a58c0624d533a3c176eac1d8c208; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
