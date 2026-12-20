# Logarithmically large avoiding sets for matching-restricted sums

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every modulus p≥4·9^k, equal-cardinality sets A,B of total size greater than p and a matching have a restricted sumset omitting at least k+1 residues. In particular the avoiding-set size grows without bound over primes. The remaining Lev conjecture is not claimed.

**Status:** Production mechanical verification passed; editorial service failed.
A registry listing is not independent human peer review.

**Immutable source:** [`d727033b29d0ef82b321ff59592e17416562b6ec`](https://github.com/n1stal/conjecture-lab/tree/d727033b29d0ef82b321ff59592e17416562b6ec)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/d727033b29d0ef82b321ff59592e17416562b6ec/PalomarPackages/OuyangAvoidance/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/d727033b29d0ef82b321ff59592e17416562b6ec/PalomarPackages/OuyangAvoidance/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46798320346)

## Original source and attribution
- [Section 5 and Remark 4.2](https://arxiv.org/html/2503.09121v3#S5)

## External citations received
- [Restricted sumsets on the critical line, wispiANt/lean-proofs](https://github.com/wispiANt/lean-proofs/blob/c10f3851cb4dd16d2c0fdedc852c4eeae5891017/restricted-sumsets-critical-line/README.md#L75) (verified 2026-12-20). The note cites the separate ternary construction as another logarithmic lower bound for matchings. External reference, not peer review. [Original citation target](https://github.com/n1stal/conjecture-lab/tree/d727033b29d0ef82b321ff59592e17416562b6ec/PalomarPackages/OuyangAvoidance).

## Lean declarations

- `OuyangAvoidance.unbounded_avoidance`
- `OuyangAvoidance.logarithmic_avoidance`
- `OuyangAvoidance.restricted_bound`
- `OuyangAvoidance.periodic_private`

## Cite this result

```bibtex
@misc{nistal2026ouyangrestrictedsumsets,
  author = {Nistal, Jaime},
  title = {{Logarithmically large avoiding sets for matching-restricted sums}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/d727033b29d0ef82b321ff59592e17416562b6ec},
  note = {Conjecture Lab, source commit d727033b29d0ef82b321ff59592e17416562b6ec; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
