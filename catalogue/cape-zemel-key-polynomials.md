# Cape–Zemel quadratic monotonicity and cubic counterexample

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Proves Conjecture 6.2 in stronger arbitrary-label form without the ascent hypothesis, using exact Demazure recursion and harmonic spaces. Disproves Conjecture 6.4 even for three distinct heights: w=465231, heights (1,4,5), content (1,1,2,2,2,2), cubic coefficient 1 outside the conjectured support. No claim about 6.1.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`a3ff3c58d1ba1027493b9797c3257cc7f2d839f3`](https://github.com/n1stal/conjecture-lab/tree/a3ff3c58d1ba1027493b9797c3257cc7f2d839f3)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/a3ff3c58d1ba1027493b9797c3257cc7f2d839f3/PalomarPackages/CapeZemel/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/a3ff3c58d1ba1027493b9797c3257cc7f2d839f3/PalomarPackages/CapeZemel/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46818353038)

## Original source and attribution
- [Conjectures 6.2 and 6.4](https://arxiv.org/html/2411.08465v1#S6)

## Lean declarations

- `CapeZemel.source_conjecture62`
- `CapeZemel.sourceMultiplicity_independent`
- `CapeCubic.not_source_conjecture64`
- `CapeCubic.witness_cubic`
- `CapeCubic.witness_not_candidate`

## Cite this result

```bibtex
@misc{nistal2026capezemelkeypolynomials,
  author = {Nistal, Jaime},
  title = {{Cape–Zemel quadratic monotonicity and cubic counterexample}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/a3ff3c58d1ba1027493b9797c3257cc7f2d839f3},
  note = {Conjecture Lab, source commit a3ff3c58d1ba1027493b9797c3257cc7f2d839f3; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
