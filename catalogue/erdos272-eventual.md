# The exact eventual maximum and nonstarred bound for arithmetic-intersection families

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Research progress on Erdős #272 and Szabó’s kernel question: for all sufficiently large n the exact maximum is binom(n,2)+1+floor((n−1)/4), every extremizer has a common point, and the exact maximum without a common point is binom(n,2)+1. The latter upper bound also holds for all finite n if some ground point is missed by one or two rows. The unrestricted all-finite-N exact formula remains open. Prior O(n) work and the licensed Szabó baseline are credited.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`47b99af9b74d9b08f7cff60f943b0110f02878df`](https://github.com/n1stal/conjecture-lab/tree/47b99af9b74d9b08f7cff60f943b0110f02878df)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/47b99af9b74d9b08f7cff60f943b0110f02878df/research/erdos272-eventual/source/EventualKernel.lean)
- [Paper (PDF)](../papers/erdos272-eventual/paper.pdf) · [LaTeX source](../papers/erdos272-eventual/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/47b99af9b74d9b08f7cff60f943b0110f02878df/research/erdos272-eventual/STATEMENTS.md)

## Original source and attribution
- [Erdős Problem 272; Szabó (1999), DOI 10.1006/eujc.1997.0176; Yang (2026), arXiv:2607.23004](https://www.erdosproblems.com/272)

## Statement and platform acknowledgements
- [Original source and credited prior work](https://www.erdosproblems.com/272) — Original statement and attribution. Erdős Problem 272; Szabó (1999), DOI 10.1006/eujc.1997.0176; Yang (2026), arXiv:2607.23004; see manuscript bibliography and proof-package credits.

## Lean declarations

- `Erdos272Eventual.erdos272_eventual_exact_and_kernel`
- `Erdos272Eventual.eventual_kernel`
- `Erdos272Eventual.eventual_exact_value`
- `Erdos272Eventual.exact_lower_bound`
- `Erdos272Eventual.eventual_exact_nonstar_second_maximum`
- `Erdos272Eventual.eventually_nonstar_bound`
- `Erdos272Eventual.second_bound_few_avoiders`
- `Erdos272Eventual.szabo_strong_from_eventual_exact`

## Cite this result

```bibtex
@misc{nistal2026erdos272eventual,
  author = {Nistal, Jaime},
  title = {{The exact eventual maximum and nonstarred bound for arithmetic-intersection families}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/47b99af9b74d9b08f7cff60f943b0110f02878df},
  note = {Conjecture Lab, source commit 47b99af9b74d9b08f7cff60f943b0110f02878df; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
