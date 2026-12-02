# Polynomial amortized exact quantum-state mass production

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Every normalized n-qubit pure state has an actual optimal clean-ancilla CNOT cost per prepared copy converging as r→∞ to L≤284(n+1)^4, with arbitrary exact single-qubit gates and all-to-all CNOTs. Resolves A33 in the original state-preparation cost model; not arbitrary unitaries, unknown-state cloning, small-r ancilla necessity, or a hardware performance claim.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`4a24b4ef7efecbf85ad2987b968c03e83ea99da4`](https://github.com/n1stal/conjecture-lab/tree/4a24b4ef7efecbf85ad2987b968c03e83ea99da4)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/4a24b4ef7efecbf85ad2987b968c03e83ea99da4/PalomarPackages/QuantumMassProduction/Solution.lean)
- [Paper (PDF)](../papers/quantum-mass-production/paper.pdf) · [LaTeX source](../papers/quantum-mass-production/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/4a24b4ef7efecbf85ad2987b968c03e83ea99da4/PalomarPackages/QuantumMassProduction/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46954988591)

## Original source and attribution
- [Section 5, p.10 (larger-copy regime), Section 1.1 circuit model; OQP A33](https://arxiv.org/abs/2212.14399v2)

## Lean declarations

- `QuantumGate.mass_production_limit`

## Cite this result

```bibtex
@misc{nistal2026quantummassproduction,
  author = {Nistal, Jaime},
  title = {{Polynomial amortized exact quantum-state mass production}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/4a24b4ef7efecbf85ad2987b968c03e83ea99da4},
  note = {Conjecture Lab, source commit 4a24b4ef7efecbf85ad2987b968c03e83ea99da4; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
