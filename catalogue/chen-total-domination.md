# Chen's total-domination conjecture for the delta complement

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every finite simple graph whose graph and delta complement have no isolated vertices, the sum of their total-domination numbers is at most the number of vertices plus twice the number of distinct vertex degrees of the original graph. This is Conjecture 4 of Pinhe Chen.

**Status:** Publicly registered in Palomar.
A registry listing is not independent human peer review.

**Immutable source:** [`519eaf69d1aa38f53663759817c66aee8f105698`](https://github.com/n1stal/conjecture-lab/tree/519eaf69d1aa38f53663759817c66aee8f105698)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/519eaf69d1aa38f53663759817c66aee8f105698/results/delta-complement-total-domination/Palomar/ChenTotalDomination/Solution.lean)
- [Public Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000025&version=1)
- [Registry verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/45963258131)

## Original source and attribution
- [Refined Nordhaus–Gaddum-Type Bounds for Roman and Total Domination on δ-Complement Graphs](https://doi.org/10.3390/math14111797) (Mathematics 14(11), 1797 (2026), Section 6.2, Conjecture 4)
- [Total domination in graphs](https://doi.org/10.1002/net.3230100304) (Networks 10(3), 211–219 (1980), ordinary-complement sum bound; see also Chen's Theorem 5)

## External citations received
- [Delta-Complement, Wolfram MathWorld](https://mathworld.wolfram.com/DeltaComplement.html) (verified 2026-12-20). The entry credits Nistal’s proof of Chen’s bound by degree classes. External reference, not peer review. [Original citation target](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000025&version=1).
- [Total domination across complementary vertex classes, richcfno1/formal-math-studies](https://github.com/richcfno1/formal-math-studies/blob/dd36ab00590087af3529d3e3edefa607fa367944/studies/total-domination-complementary-parts/writeup/main.md#L55) (verified 2026-12-20). Reference [2] credits the prior resolution of Chen’s bound and links Palomar and the pinned Lean proof. External reference, not peer review. [Original citation target](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000025&version=1).

## Lean declarations

- `DeltaNordhaus.conjecture4`

## Cite this result

```bibtex
@misc{nistal2026chentotaldomination,
  author = {Nistal, Jaime},
  title = {{Chen's total-domination conjecture for the delta complement}},
  year = {2026},
  url = {https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000025&version=1},
  note = {Conjecture Lab, source commit 519eaf69d1aa38f53663759817c66aee8f105698; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
