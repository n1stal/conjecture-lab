# Gisin’s 2007 single-PR-box simulation question

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every strictly partially entangled pure two-qubit state, a finite set of binary projective measurements has correlations not simulable by one PR box and shared randomness without communication. Local Schmidt normalization covers every such state. Not a statement about one bit or two PR boxes.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`7e15c2f657d6010c46497105ee3bcbfc8cc61791`](https://github.com/n1stal/conjecture-lab/tree/7e15c2f657d6010c46497105ee3bcbfc8cc61791)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/7e15c2f657d6010c46497105ee3bcbfc8cc61791/PalomarPackages/GisinOnePR/Solution.lean)
- [Paper (PDF)](../papers/gisin-one-pr-box/paper.pdf) · [LaTeX source](../papers/gisin-one-pr-box/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/7e15c2f657d6010c46497105ee3bcbfc8cc61791/PalomarPackages/GisinOnePR/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/47222425408)

## Original source and attribution
- [Section III.C, question 2; published Springer chapter 2009](https://arxiv.org/abs/quant-ph/0702021v2)

## Statement and platform acknowledgements
- [Nicolas Gisin](https://arxiv.org/abs/quant-ph/0702021v2) — Original open question. Full prior-work and source acknowledgements are in the pinned proof and paper.

## Related proofs of the same original problem
- [Combined problem record](problems/gisin-one-pr-classification.md)

## Earlier verified versions
- Canonical public proof and manuscript before independent hosted registry-port check: [proof](https://github.com/n1stal/conjecture-lab/blob/7a99bd59d713afd0f1091fbfd01f8f6b87fa25d3/research/gisin-one-pr-box/PROOF.md) · [hosted check](https://github.com/n1stal/conjecture-lab/actions/runs/None)

## Lean declarations

- `AllPartialPR.palomar_main_result`

## Cite this result

```bibtex
@misc{nistal2026gisinoneprbox,
  author = {Nistal, Jaime},
  title = {{Gisin’s 2007 single-PR-box simulation question}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/7e15c2f657d6010c46497105ee3bcbfc8cc61791},
  note = {Conjecture Lab, source commit 7e15c2f657d6010c46497105ee3bcbfc8cc61791; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
