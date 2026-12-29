# Polynomial amortized exact quantum-state mass production without extra qubits

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every positive n and every normalized n-qubit pure state, the actual optimal CNOT cost per prepared copy converges to the SAME limit L≤284(n+1)^4 with or without extra ancillary qubits. Original clean-ancilla theorem also covers n=0. Arbitrary exact single-qubit gates, all-to-all CNOTs; not arbitrary unitaries, unknown-state cloning, finite-copy optimality or hardware performance.

**Status:** Publicly registered in Palomar.
A registry listing is not independent human peer review.

**Immutable source:** [`60325f624539f17a8d3999413ace9ab75f5ff14c`](https://github.com/n1stal/conjecture-lab/tree/60325f624539f17a8d3999413ace9ab75f5ff14c)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/60325f624539f17a8d3999413ace9ab75f5ff14c/PalomarPackages/QuantumMassNoAncilla/NoAncillaMain.lean)
- [Paper (PDF)](../papers/quantum-mass-production/paper.pdf) · [LaTeX source](../papers/quantum-mass-production/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/60325f624539f17a8d3999413ace9ab75f5ff14c/PalomarPackages/QuantumMassNoAncilla/EXTENSION.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46958177357)
- [Public Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000021&version=1)
- [Registry verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/46989180498)

## Original source and attribution
- [Section 5, p.10 (larger-copy regime), Section 1.1 circuit model; OQP A33](https://arxiv.org/abs/2212.14399v2)

## Earlier verified versions
- Original clean-ancilla state-preparation theorem (also n=0): [proof](https://github.com/n1stal/conjecture-lab/blob/4a24b4ef7efecbf85ad2987b968c03e83ea99da4/PalomarPackages/QuantumMassProduction/PROOF.md) · [hosted check](https://github.com/n1stal/conjecture-lab/actions/runs/46954988591) · [paper](https://github.com/n1stal/conjecture-lab/blob/94f8d3f061d2625ea876c477608c45a7f26e6a31/papers/quantum-mass-production/paper.pdf)

## External citations received
- [Exact Preparation Costs of Tensor Powers, Yu-Xuan Zhang](https://zenodo.org/records/25293253/files/16.pdf#page=4) (verified 2026-12-29). p. 4 · [4]. Reference [4] names n1stal and the manuscript on state preparation without extra ancillas. [Catalogue record](https://conjectures.nist.al/results/quantum-mass-production/).

## Lean declarations

- `NoAncilla.no_extra_ancilla_polynomial`

## Cite this result

```bibtex
@misc{nistal2026quantummassproduction,
  author = {Nistal, Jaime},
  title = {{Polynomial amortized exact quantum-state mass production without extra qubits}},
  year = {2026},
  url = {https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000021&version=1},
  note = {Conjecture Lab, source commit 60325f624539f17a8d3999413ace9ab75f5ff14c; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
