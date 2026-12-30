# Sharp natural and logarithmic densities of infinite triple-free sets

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** The greatest existing natural density, greatest lower natural density, and greatest upper logarithmic density of infinite sets avoiding every positive-integer triple {x,2x,3x} are exactly 3/4, attained by even 3-adic valuation. An explicit infinite avoiding set has upper natural density at least 7/9, answering the second historical question affirmatively. The 7/9 example is not an extremal upper bound. These theorems do not determine the finite extremal constant in Erdős Problem 168. Yi Yu’s December 2026 preprint claims that this constant is transcendental; that claim has not been independently checked here. The separate rigidity theorem is outside the Lean verification.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`037c0b129a8c2f293dbe8617d6365b7380daf46b`](https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-graham-1979-infinite-triplefree-density/source/EG1979Final.lean)
- [Paper (PDF)](../papers/erdos-graham-1979-infinite-triplefree-density/paper.pdf) · [LaTeX source](../papers/erdos-graham-1979-infinite-triplefree-density/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-graham-1979-infinite-triplefree-density/STATEMENTS.md)

## Original source and attribution
- [Erdős–Graham, Old and new problems and results in combinatorial number theory (1979), printed p.336; 1980 monograph p.20](https://users.renyi.hu/~p_erdos/1979-07.pdf#page=12)

## Statement and platform acknowledgements
- [Original source and credited prior work](https://users.renyi.hu/~p_erdos/1979-07.pdf#page=12) — Original statement and attribution. Erdős–Graham, Old and new problems and results in combinatorial number theory (1979), printed p.336; 1980 monograph p.20; see manuscript bibliography and proof-package credits.
- [Yi Yu](https://zenodo.org/records/25646723) — Later claim about the finite extremal constant. The 26 December 2026 preprint (first posted 23 December) claims transcendence for the limit of finite extremizers. The author reports no human peer review. This is not a verification of that claim or a source for the infinite-set density theorem.

## External citations received
- [The cost of a common choice in arithmetic averages and Dirichlet series, Alexandr Martinevski](https://hexagonmath.org/pdf/2612.10583v1#page=18) (verified 2026-12-29). p. 18 and [10] (p. 23). Martinevski extends the weighted covering argument in Nistal’s Lemma 2 and Theorems 1 and 3. [Catalogue record](https://conjectures.nist.al/results/erdos-graham-1979-infinite-triplefree-density/).

## Lean declarations

- `ErdosGraham1979.erdos_graham1979_infinite_density_questions`
- `ErdosGraham1979.max_natural_density`
- `ErdosGraham1979.max_lower_density`
- `ErdosGraham1979.max_upper_log_density`
- `ErdosGraham1979.upper_density_can_be_larger`
- `ErdosGraham1979.mass_dual_bound`

## Cite this result

```bibtex
@misc{nistal2026erdosgraham1979infinitetriplefreedensity,
  author = {Nistal, Jaime},
  title = {{Sharp natural and logarithmic densities of infinite triple-free sets}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b},
  note = {Conjecture Lab, source commit 037c0b129a8c2f293dbe8617d6365b7380daf46b; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
