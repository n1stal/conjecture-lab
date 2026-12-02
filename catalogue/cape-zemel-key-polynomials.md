# Cape–Zemel quadratic monotonicity and cubic counterexample

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Proves Conjecture 6.2 in stronger arbitrary-label form without the ascent hypothesis, using exact Demazure recursion and harmonic spaces. Disproves Conjecture 6.4 even for three distinct heights: w=465231, heights (1,4,5), content (1,1,2,2,2,2), cubic coefficient 1 outside the conjectured support. No claim about 6.1.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`41b53a984e15cb009f91f163890ecd9a92252e2e`](https://github.com/n1stal/conjecture-lab/tree/41b53a984e15cb009f91f163890ecd9a92252e2e)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/41b53a984e15cb009f91f163890ecd9a92252e2e/PalomarPackages/CapeZemel/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/41b53a984e15cb009f91f163890ecd9a92252e2e/PalomarPackages/CapeZemel/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46815940736)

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
  url = {https://github.com/n1stal/conjecture-lab/tree/41b53a984e15cb009f91f163890ecd9a92252e2e},
  note = {Conjecture Lab, source commit 41b53a984e15cb009f91f163890ecd9a92252e2e; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
