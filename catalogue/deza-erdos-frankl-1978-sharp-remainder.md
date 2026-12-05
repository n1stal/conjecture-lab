# The remainder in the Deza–Erdős–Frankl local intersection bound is necessary

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Refutes the entire 1978 eventual local-pair product conjecture. For every r≥1, fixed q=2, k=2r+2, L={2,4,…,2r}, on all sufficiently large even n=8+2m explicit actual uniform families exceed the literal product by order n^(r−1), matching the old theorem’s remainder. Exact inclusion-exclusion count and sharp positive lower remainder are formalized; the exact leading asymptotic is derived in the paper. For rank four with allowed intersection {2}, the exact extremal value is n−1 for all n≥193, both parities. The old theorem with remainder remains valid.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`037c0b129a8c2f293dbe8617d6365b7380daf46b`](https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/deza-erdos-frankl-1978-sharp-remainder/source/DEF1978FourExact.lean)
- [Paper (PDF)](../papers/deza-erdos-frankl-1978-sharp-remainder/paper.pdf) · [LaTeX source](../papers/deza-erdos-frankl-1978-sharp-remainder/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/deza-erdos-frankl-1978-sharp-remainder/STATEMENTS.md)

## Original source and attribution
- [Deza–Erdős–Frankl (1978), Theorem 8, p.371 and Remark 4, p.380](https://www.renyi.hu/~p_erdos/1978-12.pdf#page=12)

## Statement and platform acknowledgements
- [Original source and credited prior work](https://www.renyi.hu/~p_erdos/1978-12.pdf#page=12) — Original statement and attribution. Deza–Erdős–Frankl (1978), Theorem 8, p.371 and Remark 4, p.380; see manuscript bibliography and proof-package credits.

## Lean declarations

- `DezaErdosFrankl1978.deza_erdos_frankl1978_remark4_false`
- `DezaErdosFrankl1978.sharp_remainder_every_r`
- `DezaErdosFrankl1978.native_exact_count`
- `DezaErdosFrankl1978.four_exact_eventually`

## Cite this result

```bibtex
@misc{nistal2026dezaerdosfrankl1978sharpremainder,
  author = {Nistal, Jaime},
  title = {{The remainder in the Deza–Erdős–Frankl local intersection bound is necessary}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b},
  note = {Conjecture Lab, source commit 037c0b129a8c2f293dbe8617d6365b7380daf46b; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
