# Linear union-closed weight stability and dense marked-core Frankl-completeness

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For all cardinalities and finite grounds, an actual union-closed family lies within K times its weight excess of a canonical minimum-weight family. New verified dense marked-core extension: for every nonempty marked J in an arbitrary finite union-closed family, uniform average intersection size is at least |J|/2 at pure-subcube density ≥2/3, with an actual sharp witness below that density for every |J|≥3. A strictly lower explicit universal density 2/3−ε suffices for existence of an abundant marked coordinate across every arbitrary exterior extension of any actual configuration supported on J. Uniform mean is not extended below 2/3. This is not full Frankl or a claim of sharper ambient-density criterion. 33 independent fresh parents and 12 fresh exact companions, unchanged prior source and citations.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`c9284e6fcace29b0782e39b924849565095a0abd`](https://github.com/n1stal/conjecture-lab/tree/c9284e6fcace29b0782e39b924849565095a0abd)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/c9284e6fcace29b0782e39b924849565095a0abd/research/all-m-uc-stability/expanded-v4/lean/DenseFCNearFinal.lean)
- [Paper (PDF)](../papers/all-m-uc-stability/paper.pdf) · [LaTeX source](../papers/all-m-uc-stability/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/c9284e6fcace29b0782e39b924849565095a0abd/research/all-m-uc-stability/expanded-v4/README.md)

## Original source and attribution
- [Eccles §7 p.18 general open stability direction (2013 preprint); journal DOI 10.1017/S0963548315000176](https://arxiv.org/abs/1311.2298)

## Statement and platform acknowledgements
- [Tom Eccles](https://arxiv.org/abs/1311.2298) — Original general stability direction and rooted-family machinery. No separate numbered conjecture claimed; original §7 open direction.
- [Balla–Bollobás–Eccles](https://igorballa.com/nov-30-UC.pdf#page=8) — Known canonical minimum-weight family and exact extremizer. The extremal family is prior work, not a new discovery.
- [Ellis–Keller–Lifshitz](https://arxiv.org/abs/1612.06680) — Prior edge-stability theorem, independently reconstructed for downsets. No novelty claimed for prior hereditary edge-stability theorem itself. The local proof replaces an external assumption.
- [Reimer and Rodaro](https://arxiv.org/abs/1208.5371v2) — Prior average-size and relative rising arguments. Relative upper-ideal argument and antecedents credited in manuscript.
- [Karpas](https://arxiv.org/abs/1708.01434) — Prior ambient-density Frankl criterion. Distinct weaker/stronger comparison: here marked-core and arbitrary exterior extensions, not an ambient-density improvement.

## Related proofs of the same original problem
- [Combined problem record](problems/eccles-union-closed-weight-stability.md)

## Earlier verified versions
- Original immutable 33-module all-cardinality stability proof and paper: [proof](https://github.com/n1stal/conjecture-lab/blob/28b789ace217bc3361e9f7a8a0b948d355a3cfb5/research/all-m-uc-stability/README.md) · [hosted check](https://github.com/n1stal/conjecture-lab/actions/runs/None)

## Lean declarations

- `UCSizeStability.all_cardinality_linear_stability`
- `UCSizeStability.DenseFC.dense_two_thirds_weight`
- `UCSizeStability.DenseFC.dense_two_thirds_frankl`
- `UCSizeStability.DenseFC.dense_uniform_sharp_witness`
- `UCSizeStability.DenseFC.marked_density_threshold_strict`
- `UCSizeStability.DenseFC.dense_configuration_extension`

## Cite this result

```bibtex
@misc{nistal2026allmucstability,
  author = {Nistal, Jaime},
  title = {{Linear union-closed weight stability and dense marked-core Frankl-completeness}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/c9284e6fcace29b0782e39b924849565095a0abd},
  note = {Conjecture Lab, source commit c9284e6fcace29b0782e39b924849565095a0abd; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
