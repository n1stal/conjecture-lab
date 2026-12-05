# The sharp centroid radius of nonseparable polynomial lemniscates

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every degree n≥1, a filled unit lemniscate of an actual monic complex polynomial that cannot be separated by a line lies within distance 2^(1−1/n) of the arithmetic mean of its roots, and equality is attained by connected collinear root examples. The scalar exact Chebyshev equality and general real normed-space upper bound are also verified; physical equality classification and all-normed-space attainment are mathematical companions. Answers the 1976 nonseparability radius-two question and the 2026 fixed-degree radius question, crediting prior connected planar/projection results.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`037c0b129a8c2f293dbe8617d6365b7380daf46b`](https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-nonseparable-centroid-radius-1976/source/CentroidReleaseFinal.lean)
- [Paper (PDF)](../papers/erdos-nonseparable-centroid-radius-1976/paper.pdf) · [LaTeX source](../papers/erdos-nonseparable-centroid-radius-1976/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-nonseparable-centroid-radius-1976/STATEMENTS.md)

## Original source and attribution
- [Erdős, Extremal problems on polynomials (1976), §5 printed p.351; Ferudun (2026), Question 1.4, DOI 10.5281/zenodo.23422190](https://www.renyi.hu/~p_erdos/1976-12.pdf)

## Statement and platform acknowledgements
- [Original source and credited prior work](https://www.renyi.hu/~p_erdos/1976-12.pdf) — Original statement and attribution. Erdős, Extremal problems on polynomials (1976), §5 printed p.351; Ferudun (2026), Question 1.4, DOI 10.5281/zenodo.23422190; see manuscript bibliography and proof-package credits.

## Lean declarations

- `Erdos1976Centroid.centered_interval_radius`
- `Erdos1976Centroid.centered_interval_equality`
- `Erdos1976Centroid.centered_interval_sharp_witness`
- `Erdos1976Centroid.nonseparable_centroid_power_bound`
- `Erdos1976Centroid.erdos_1976_nonseparable_centroid`
- `Erdos1976Centroid.nonseparable_centroid_sharp_witness`
- `Erdos1976Centroid.normed_nonseparable_centroid_power_bound`

## Cite this result

```bibtex
@misc{nistal2026erdosnonseparablecentroidradius1976,
  author = {Nistal, Jaime},
  title = {{The sharp centroid radius of nonseparable polynomial lemniscates}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b},
  note = {Conjecture Lab, source commit 037c0b129a8c2f293dbe8617d6365b7380daf46b; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
