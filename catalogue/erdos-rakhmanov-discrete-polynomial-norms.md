# A logarithmic lower bound for discrete polynomial norms at arbitrary sampling sites

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every 0≤d<N and arbitrary distinct N sites on the interval or unit circle, the norming constant of actual degree-≤d polynomials is at least (1/100)(1+log(N/(N−d))). A stronger arbitrary b-dimensional complex polynomial-subspace bound is (1/100)(1+log(1+D/R)), R=1+max(D+1−b,N−b), when sampling a degree-≤D space is injective; otherwise the constant is infinite. Quantitative native polynomial witnesses use strict margin 1/200. Answers the interval and circle versions of Rakhmanov 2007 Problem 2, Rakhmanov–Shekhtman 2006 Conjectures 1 and 3, and the 1991 Erdős near-critical claim, recovering the credited 1967 theorem. The minimizing sampling configuration, separate data-interpolation conjecture and optimal numerical constant are not addressed.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`037c0b129a8c2f293dbe8617d6365b7380daf46b`](https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-rakhmanov-discrete-polynomial-norms/source/NormingHistorical.lean)
- [Paper (PDF)](../papers/erdos-rakhmanov-discrete-polynomial-norms/paper.pdf) · [LaTeX source](../papers/erdos-rakhmanov-discrete-polynomial-norms/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-rakhmanov-discrete-polynomial-norms/STATEMENTS.md)

## Original source and attribution
- [Rakhmanov, Annals of Mathematics 165 (2007), Problem 2, pp.61–62 (1.19); Rakhmanov–Shekhtman, JAT 139 (2006), Conjectures 1 and 3; Erdős 1991 p.259 (13), 1967 Theorem 6.](https://doi.org/10.4007/annals.2007.165.55)

## Statement and platform acknowledgements
- [Paul Erdős](https://old.renyi.hu/bolyai_archivum/58.PDF#page=260) — problem proposer. 1991 p.259 (13). Credited 1967 Theorem 6.
- [Evgenii A. Rakhmanov](https://doi.org/10.4007/annals.2007.165.55) — problem proposer. 2007 Problem 2, interval and circle.
- [Boris Shekhtman](https://doi.org/10.1016/j.jat.2004.06.006) — problem proposer and prior progress. 2006 joint Conjectures 1 and 3; earlier partial divergence result.

## Lean declarations

- `ErdosDiscreteNorm.rakhmanov2007_interval_lower`
- `ErdosDiscreteNorm.rakhmanov2007_circle_lower`
- `ErdosDiscreteNorm.rakhmanov_shekhtman2006_conjecture3`
- `ErdosDiscreteNorm.rakhmanov_shekhtman2006_conjecture1`
- `ErdosDiscreteNorm.erdos1991_p259_near_critical`
- `ErdosDiscreteNorm.erdos1967_theorem6`

## Cite this result

```bibtex
@misc{nistal2026erdosrakhmanovdiscretepolynomialnorms,
  author = {Nistal, Jaime},
  title = {{A logarithmic lower bound for discrete polynomial norms at arbitrary sampling sites}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b},
  note = {Conjecture Lab, source commit 037c0b129a8c2f293dbe8617d6365b7380daf46b; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
