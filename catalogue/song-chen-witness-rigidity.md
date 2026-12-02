# Song–Chen Conjectures 12 and 13: extremal negativity and antisymmetric rigidity

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every positive square local dimension, no normalized nondecomposable entanglement witness attains the conjectured maximum negativity. Every dimension m(m−1)/2 subspace whose unit vectors have largest Schmidt amplitude at most 1/√2 is locally unitarily equivalent to the antisymmetric subspace. Both original conjectures are formalized; the broader rectangular and Frobenius equality results in the paper are mathematical-only extensions. Source is arXiv v2; the final journal text has not been independently checked.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`365d52fe40ffc44c2190137494c7c232f8abfa94`](https://github.com/n1stal/conjecture-lab/tree/365d52fe40ffc44c2190137494c7c232f8abfa94)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/365d52fe40ffc44c2190137494c7c232f8abfa94/PalomarPackages/SongChenWitnessRigidity/Solution.lean)
- [Paper (PDF)](../papers/song-chen-witness-rigidity/paper.pdf) · [LaTeX source](../papers/song-chen-witness-rigidity/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/365d52fe40ffc44c2190137494c7c232f8abfa94/PalomarPackages/SongChenWitnessRigidity/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46991337697)

## Original source and attribution
- [Conjectures 12 and 13, p.8](https://arxiv.org/abs/2508.11308v2)

## Statement and platform acknowledgements
- [The Omega Institute / trureturing](https://github.com/the-omega-institute/trureturing/tree/67e0167006da3fc4a2d9e10b5a3489775e208777/D5/S3/Quantum/Entanglement/AbsoluteSeparability) — Prior finite moment and block-positive Frobenius bound formalization (Apache-2.0); equality and rigidity are the new conclusions.. Exact upstream source and license credited in the paper and NOTICE.

## Lean declarations

- `SongChen.conjecture12`
- `SongChen.conjecture13_subspace`

## Cite this result

```bibtex
@misc{nistal2026songchenwitnessrigidity,
  author = {Nistal, Jaime},
  title = {{Song–Chen Conjectures 12 and 13: extremal negativity and antisymmetric rigidity}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/365d52fe40ffc44c2190137494c7c232f8abfa94},
  note = {Conjecture Lab, source commit 365d52fe40ffc44c2190137494c7c232f8abfa94; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
