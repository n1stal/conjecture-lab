# Reflection of exceptional breakpoints for k-wise independent bits

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** In the binomial-moment linear program for the largest probability that all k-wise independent Bernoulli bits are 1, every interior exceptional basis transition at bias p has a reflected exceptional transition at bias 1-p. This establishes Conjecture 5.11 of Berend, Ernst, Kontorovich and Kumar over its full stated range of n and even k; it does not address the rationality of breakpoints.

**Status:** Publicly registered in Palomar.
A registry listing is not independent human peer review.

**Immutable source:** [`61547c5decdee20dd8b049fbc28c45b75caaacd6`](https://github.com/n1stal/conjecture-lab/tree/61547c5decdee20dd8b049fbc28c45b75caaacd6)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/61547c5decdee20dd8b049fbc28c45b75caaacd6/PalomarPackages/BerendBinomial/Palomar/BerendBinomial/Solution.lean)
- [Public Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000041&version=1)
- [Registry verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/46004214010)

## Original source and attribution
- [Exact Expressions for the Maximal Probability that all k-wise Independent Bits are 1](https://doi.org/10.1007/s10959-026-01487-4) (Section 5.4, Conjecture 5.11; Section 3.2 for the dual-feasible bases)

## External citations received
- [k-Wise Independence, Wolfram MathWorld](https://mathworld.wolfram.com/k-WiseIndependence.html) (verified 2026-12-02). The entry credits Nistal’s exceptional-breakpoint reflection, separately crediting Hermann’s prior optimal-support reflection. External reference, not peer review. [Original citation target](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000041&version=1).

## Lean declarations

- `BerendBinomial.source_exceptional_reflect`

## Cite this result

```bibtex
@misc{nistal2026bekac511,
  author = {Nistal, Jaime},
  title = {{Reflection of exceptional breakpoints for k-wise independent bits}},
  year = {2026},
  url = {https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000041&version=1},
  note = {Conjecture Lab, source commit 61547c5decdee20dd8b049fbc28c45b75caaacd6; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
