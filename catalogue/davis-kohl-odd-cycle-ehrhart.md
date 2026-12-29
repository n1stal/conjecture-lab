# Davis–Kohl odd-cycle Ehrhart conjecture

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Proves Conjecture 3.15 for every odd cycle of length at least five: the stable-set polytope of the complement has Ehrhart numerator equal to the perfectly matchable set polynomial plus one monomial. Completes the missing case; even case established by Davis and Kohl.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`a5266504aede67899e8f308faaff526ddc0de6fd`](https://github.com/n1stal/conjecture-lab/tree/a5266504aede67899e8f308faaff526ddc0de6fd)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/a5266504aede67899e8f308faaff526ddc0de6fd/PalomarPackages/DavisKohlOdd/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/a5266504aede67899e8f308faaff526ddc0de6fd/PalomarPackages/DavisKohlOdd/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46825957174)

## Original source and attribution
- [Conjecture 3.15, odd cycles](https://arxiv.org/abs/2207.14759)

## External citations received
- [Fractional Perfect Matchings, Ehrhart Periods, and Mahler Products of Cycle Polytopes, Lluis Eriksson](https://airr.science/papers/ARR-2026-2H8S1QJ1H286RRJR/ARR-2026-2H8S1QJ1H286RRJR-v2.pdf#page=8) (verified 2026-12-29). v2 · pp. 1–2, 8, 21 · [23]. Attributes a prior numerator calculation for odd-cycle complements to the Conjecture Lab proof. [Catalogue record](https://conjectures.nist.al/results/davis-kohl-odd-cycle-ehrhart/).

## Lean declarations

- `DK.davis_kohl_conjecture_odd`

## Cite this result

```bibtex
@misc{nistal2026daviskohloddcycleehrhart,
  author = {Nistal, Jaime},
  title = {{Davis–Kohl odd-cycle Ehrhart conjecture}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/a5266504aede67899e8f308faaff526ddc0de6fd},
  note = {Conjecture Lab, source commit a5266504aede67899e8f308faaff526ddc0de6fd; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
