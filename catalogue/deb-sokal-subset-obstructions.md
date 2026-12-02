# Deb–Sokal higher-order Stirling subset obstructions

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Proves the remaining negative branch of Conjecture 1.4(d) for every order r≥3 by a uniformly negative Hankel coefficient. Resolves the precise third-order subset nonreal-root question in §7.1 for every n≥4, with exact real-splitting threshold n≤3. Prior positive cases and established higher-order nonreal-root cases credited.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`6b3fa57ee711132501037161e982ef42513e6b98`](https://github.com/n1stal/conjecture-lab/tree/6b3fa57ee711132501037161e982ef42513e6b98)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/6b3fa57ee711132501037161e982ef42513e6b98/PalomarPackages/DebSokalSubset/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/6b3fa57ee711132501037161e982ef42513e6b98/PalomarPackages/DebSokalSubset/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46822281370)

## Original source and attribution
- [Conjecture 1.4(d), Appendix C and §7.1 after Corollary 7.3](https://arxiv.org/html/2507.18959)

## Lean declarations

- `SubsetHankel.subset_hankel_negative`
- `SubsetHankel.subset_not_CHTP`
- `ThirdSubset.subset_nonreal_complex`
- `ThirdSubset.subset_splits_iff`

## Cite this result

```bibtex
@misc{nistal2026debsokalsubsetobstructions,
  author = {Nistal, Jaime},
  title = {{Deb–Sokal higher-order Stirling subset obstructions}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/6b3fa57ee711132501037161e982ef42513e6b98},
  note = {Conjecture Lab, source commit 6b3fa57ee711132501037161e982ef42513e6b98; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
