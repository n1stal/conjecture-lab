# Linear stability of minimum-weight union-closed families at every cardinality

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every nonempty actual finite union-closed family F, a canonical extremizer G of the same cardinality on the same ground has minimum total set size against all finite competing grounds and |F△G|≤K(w(F)−w(G)) for a universal constant K. Resolves Eccles §7 general stability direction, not a numbered conjecture; reconstructs prior Ellis–Keller–Lifshitz hereditary stability without an external axiom. Sharpness and dense-core half-frequency companion are mathematical, not this Lean endpoint. Full Frankl conjecture remains open.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`28b789ace217bc3361e9f7a8a0b948d355a3cfb5`](https://github.com/n1stal/conjecture-lab/tree/28b789ace217bc3361e9f7a8a0b948d355a3cfb5)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/28b789ace217bc3361e9f7a8a0b948d355a3cfb5/research/all-m-uc-stability/source/lean/UCSizeFinal.lean)
- [Paper (PDF)](../papers/all-m-uc-stability/paper.pdf) · [LaTeX source](../papers/all-m-uc-stability/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/28b789ace217bc3361e9f7a8a0b948d355a3cfb5/research/all-m-uc-stability/README.md)

## Original source and attribution
- [Eccles §7 p.18 general open stability direction (2013 preprint); journal DOI 10.1017/S0963548315000176](https://arxiv.org/abs/1311.2298)

## Statement and platform acknowledgements
- [Tom Eccles](https://arxiv.org/abs/1311.2298) — Original general stability direction and rooted-family machinery. No separate numbered conjecture claimed; original §7 open direction.
- [Balla–Bollobás–Eccles](https://igorballa.com/nov-30-UC.pdf#page=8) — Known canonical minimum-weight family and exact extremizer. The extremal family is prior work, not a new discovery.
- [Ellis–Keller–Lifshitz](https://arxiv.org/abs/1612.06680) — Prior edge-stability theorem, independently reconstructed for downsets. No novelty claimed for prior hereditary edge-stability theorem itself. The local proof replaces an external assumption.

## Related proofs of the same original problem
- [Combined problem record](problems/eccles-union-closed-weight-stability.md)

## Lean declarations

- `UCSizeStability.all_cardinality_linear_stability`

## Cite this result

```bibtex
@misc{nistal2026allmucstability,
  author = {Nistal, Jaime},
  title = {{Linear stability of minimum-weight union-closed families at every cardinality}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/28b789ace217bc3361e9f7a8a0b948d355a3cfb5},
  note = {Conjecture Lab, source commit 28b789ace217bc3361e9f7a8a0b948d355a3cfb5; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
