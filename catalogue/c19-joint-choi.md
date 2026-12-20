# Joint Choi-spectrum collisions in channel-induced ensembles

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every number h≥2 of separated local quantum errors, two lists of full-Choi-rank qubit Pauli channels, identical at all but one site, yield distinct joint Choi purities but exactly equal full limiting Born-weighted retained-qubit density-matrix probability laws. Actual CPTP and arbitrary-reference complete positivity, literal tensor Choi and Borel law, strict Lean. Gu's prior single-site rank-four collision and exact D≥3 identification are credited. Mixed ranks, reciprocal-symmetric injectivity and inverse stability are independently audited mathematical companions only. All-rank-three-only profiles remain open.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`81b7001b346f567ea73bf98c7a86cf895082091a`](https://github.com/n1stal/conjecture-lab/tree/81b7001b346f567ea73bf98c7a86cf895082091a)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/81b7001b346f567ea73bf98c7a86cf895082091a/PalomarPackages/JointChoiCollision/Solution.lean)
- [Paper (PDF)](../papers/c19-joint-choi/paper.pdf) · [LaTeX source](../papers/c19-joint-choi/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/81b7001b346f567ea73bf98c7a86cf895082091a/PalomarPackages/JointChoiCollision/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/47244912963)

## Original source and attribution
- [Yu–Kos, arXiv:2610.31580v1, §§II.2 and VII; residual joint inverse problem identified in OQM issue #51](https://arxiv.org/abs/2610.31580)

## Statement and platform acknowledgements
- [X.-H. Yu and P. Kos](https://arxiv.org/abs/2610.31580) — Original channel-induced ensemble and joint inverse question. Literal limiting Born law and separated-error joint normalized Choi tensor.
- [Jinfu Gu](https://github.com/jpbruneton/open_quantum_problems/issues/51) — Prior single-site collision and exact D≥3 identification, OQM issue #51. Not claimed new; joint factorized h≥2 extension is the verified result.

## Earlier verified versions
- Canonical public Lean proof and manuscript before hosted independent registry port: [proof](https://github.com/n1stal/conjecture-lab/blob/66de2cbfa4dbd6b045b879dca874a4daf89ad6c9/research/c19-joint-choi/README.md)

## External citations received
- [Open Quantum Problems literature update, 2026-12-08](https://github.com/jpbruneton/open_quantum_problems/blob/91e8a437c4ca4aa2ff5b941fd4fde64276442927/docs/reviews/2026-12-08-literature-update.md#L49) (verified 2026-12-20). The literature note credits the earlier several-error collision case by short commit. External reference, not peer review. [Original citation target](https://github.com/n1stal/conjecture-lab/tree/81b7001b346f567ea73bf98c7a86cf895082091a).

## Lean declarations

- `C19.palomar_main_result`

## Cite this result

```bibtex
@misc{nistal2026c19jointchoi,
  author = {Nistal, Jaime},
  title = {{Joint Choi-spectrum collisions in channel-induced ensembles}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/81b7001b346f567ea73bf98c7a86cf895082091a},
  note = {Conjecture Lab, source commit 81b7001b346f567ea73bf98c7a86cf895082091a; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
