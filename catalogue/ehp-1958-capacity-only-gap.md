# A capacity-only gap for polynomial lemniscate components does not exist

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every prescribed positive subunit transfinite diameter c and each target fraction t<1, a fixed compact K of exact diameter-capacity c satisfies C_n(K)>tn for all sufficiently large n; K can be chosen outside all closed unit disks. Refutes the explicit 1958 capacity-only parenthetical; the known set-dependent gap remains valid.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`ac79cc02548ce3cdf568b87490edb37c36b0c483`](https://github.com/n1stal/conjecture-lab/tree/ac79cc02548ce3cdf568b87490edb37c36b0c483)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/ac79cc02548ce3cdf568b87490edb37c36b0c483/research/ehp-1958-capacity-only-gap/source/EHPUniformFinal.lean)
- [Paper (PDF)](../papers/ehp-1958-capacity-only-gap/paper.pdf) · [LaTeX source](../papers/ehp-1958-capacity-only-gap/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/ac79cc02548ce3cdf568b87490edb37c36b0c483/research/ehp-1958-capacity-only-gap/STATEMENTS.md)

## Original source and attribution
- [Erdős–Herzog–Piranian, Metric properties of polynomials (1958), Problem 6 printed p.139, capacity-only parenthetical](https://users.renyi.hu/~p_erdos/1958-05.pdf)

## Statement and platform acknowledgements
- [Paul Erdős, Fritz Herzog and George Piranian](https://users.renyi.hu/~p_erdos/1958-05.pdf) — Authors of the original historical alternatives. Problem 6, printed p.139, explicit capacity-only parenthetical.
- [Subhajit Ghosh and K. Ramachandran](https://arxiv.org/abs/2312.13673) — Prior set-dependent bound. Theorem 2.1(a); their known set-dependent gap is unaffected.

## Lean declarations

- `GHRAOne.fixed_capacity_many_components_outside_unit_disk`
- `GHRAOne.no_capacity_only_uniform_gap_outside_unit_disk`
- `GHRAOne.fixed_capacity_many_components`
- `GHRAOne.no_capacity_only_uniform_gap`

## Cite this result

```bibtex
@misc{nistal2026ehp1958capacityonlygap,
  author = {Nistal, Jaime},
  title = {{A capacity-only gap for polynomial lemniscate components does not exist}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/ac79cc02548ce3cdf568b87490edb37c36b0c483},
  note = {Conjecture Lab, source commit ac79cc02548ce3cdf568b87490edb37c36b0c483; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
