# Uniform convergence of the arithmetic means of a Lagrange interpolation process

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** There is one triangular array of actual distinct nodes in (−1,1), with exactly n nodes in row n, such that the ordinary cross-row arithmetic means of Lagrange interpolation polynomials converge uniformly on [−1,1] for every continuous real function. This negates the arbitrary-node divergence question posed in 1991. The separate fixed Chebyshev-root question is not claimed.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`6af2c704a3535da605fd896a7c26e2a40cdfb7ff`](https://github.com/n1stal/conjecture-lab/tree/6af2c704a3535da605fd896a7c26e2a40cdfb7ff)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/6af2c704a3535da605fd896a7c26e2a40cdfb7ff/research/erdos-1991-uniform-cesaro-convergence/source/UniCesaroFinal.lean)
- [Paper (PDF)](../papers/erdos-1991-uniform-cesaro-convergence/paper.pdf) · [LaTeX source](../papers/erdos-1991-uniform-cesaro-convergence/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/6af2c704a3535da605fd896a7c26e2a40cdfb7ff/research/erdos-1991-uniform-cesaro-convergence/STATEMENTS.md)

## Original source and attribution
- [Erdős, Problems and results on polynomials and interpolation, printed p.254](https://old.renyi.hu/bolyai_archivum/58.PDF)

## Statement and platform acknowledgements
- [Paul Erdős](https://old.renyi.hu/bolyai_archivum/58.PDF) — Original historical statement. Erdős, Problems and results on polynomials and interpolation, printed p.254

## Lean declarations

- `Erdos1991Cesaro.Uniform.exists_uniformly_bounded_array`
- `Erdos1991Cesaro.Uniform.erdos1991_uniform_cesaro`
- `Erdos1991Cesaro.Uniform.erdos1991_no_universal_divergence`

## Cite this result

```bibtex
@misc{nistal2026erdos1991uniformcesaroconvergence,
  author = {Nistal, Jaime},
  title = {{Uniform convergence of the arithmetic means of a Lagrange interpolation process}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/6af2c704a3535da605fd896a7c26e2a40cdfb7ff},
  note = {Conjecture Lab, source commit 6af2c704a3535da605fd896a7c26e2a40cdfb7ff; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
