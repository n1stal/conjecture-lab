# Van Cott–Zhang prefix patterns for every length at least eleven

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every n at least eleven there is an n-denomination coin system in which greedy change is optimal for every amount in the first three prefixes and the full system, but not in any intervening prefix. This refutes the general prohibition in Conjecture 5.2(1) at each length 3r+1 for r at least four. At every length 3r+2 for r at least four there is a counterexample to the exhaustiveness claim in 5.2(3), outside both families D and G.

**Status:** Publicly registered in Palomar.
A registry listing is not independent human peer review.

**Immutable source:** [`9f891135a6c882e6f3579a2dd8855db270e34f2f`](https://github.com/n1stal/conjecture-lab/tree/9f891135a6c882e6f3579a2dd8855db270e34f2f)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/9f891135a6c882e6f3579a2dd8855db270e34f2f/Palomar/CoinFamily/Solution.lean)
- [Public Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000001&version=1)
- [Registry verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/45911173920)

## Original source and attribution
- [The Change-Making Problem for Six Coin Values and Beyond](https://doi.org/10.1016/j.disc.2025.114669) (Theorem 4.3, Definition 5.1, Conjecture 5.2; https://arxiv.org/html/2303.00078v2#S5)
- [Conjecture Lab's initial 13-denomination counterexample](https://github.com/n1stal/conjecture-lab/blob/4bf25fe2b3d1ae65cbc6edaec3a541009e5bf7f8/results/van-cott-zhang-521/PROOF.md)

## Related proofs of the same original problem
- [Combined problem record](problems/van-cott-zhang-conjecture-5-2.md)

## External citations received
- [Change-Making Problem, Wolfram MathWorld](https://mathworld.wolfram.com/Change-MakingProblem.html) (verified 2026-12-20). The entry credits Nistal’s prefix-pattern constructions for every length at least eleven. External reference, not peer review. [Original citation target](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000001&version=1).
- [Counterexample coin systems at every length at least eleven, AI Proof Watch assessment](https://aiproofwatch.com/updates/van-cott-zhang-prefix-patterns-for-every-length-at-least-eleven-b57c3c6d) (verified 2026-12-20). The source-based assessment cites the versioned Palomar entry and links the pinned proof materials. External reference, not peer review. [Original citation target](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000001&version=1).

## Lean declarations

- `CoinOrder.Family.every_length_ge_eleven`
- `CoinOrder.Family.general_prohibition_fails`
- `CoinOrder.Family.classification_fails`
- `CoinOrder.Family.conjecture523_false`

## Cite this result

```bibtex
@misc{nistal2026vancottzhang521,
  author = {Nistal, Jaime},
  title = {{Van Cott–Zhang prefix patterns for every length at least eleven}},
  year = {2026},
  url = {https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000001&version=1},
  note = {Conjecture Lab, source commit 9f891135a6c882e6f3579a2dd8855db270e34f2f; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
