# Sharp finite and asymptotic Randić bounds in terms of matching number

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** All finite graphs satisfy the exact conjectured extension R≥(3/2)k^(2/3)−√(k/2) and the optimal universal constant bound R≥k^(2/3), attained at K₂. The optimal ratio at matching number k tends to 3·2^(−1/3), with uniform all-graph lower and explicit upper witnesses for every large k. Prior weaker Left to Solve result and source windmill construction credited.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`79e1d0f2859c735a64e3c90770fa8d4f96aad99b`](https://github.com/n1stal/conjecture-lab/tree/79e1d0f2859c735a64e3c90770fa8d4f96aad99b)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/79e1d0f2859c735a64e3c90770fa8d4f96aad99b/PalomarPackages/RandicSharp/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/79e1d0f2859c735a64e3c90770fa8d4f96aad99b/PalomarPackages/RandicSharp/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46822198408)

## Original source and attribution
- [Section 5, following Theorem 8 and Conjecture 9](https://arxiv.org/html/2402.12884v3#S5)

## Lean declarations

- `AkbariRandic.nearperfect_bound_all`
- `AkbariRandic.sharp_bound_all`
- `AkbariRandic.sharpness_K2`
- `AkbariRandic.asymptotic_lower_all`
- `AkbariRandic.asymptotic_sharp_limit`

## Cite this result

```bibtex
@misc{nistal2026akbarirandicsharp,
  author = {Nistal, Jaime},
  title = {{Sharp finite and asymptotic Randić bounds in terms of matching number}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/79e1d0f2859c735a64e3c90770fa8d4f96aad99b},
  note = {Conjecture Lab, source commit 79e1d0f2859c735a64e3c90770fa8d4f96aad99b; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
