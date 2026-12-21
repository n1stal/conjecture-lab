# A counterexample and infinite family for Turau's amnesiac flooding conjecture

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** A connected non-bipartite graph on 24 vertices has radius 10 and floods in three synchronous rounds from four sources, so its optimal four-source flooding time t satisfies 4t ≤ 12 < 13. Repeating the gadget gives a counterexample to Turau's Section 8 inequality for every source count k ≥ 4, with exact radius floor(5k/2) and optimal k-source flooding time at most 3.

**Status:** Publicly registered in Palomar.
A registry listing is not independent human peer review.

**Immutable source:** [`d77d1144fa33ee24ced91f8873f4a1d56567abe3`](https://github.com/n1stal/conjecture-lab/tree/d77d1144fa33ee24ced91f8873f4a1d56567abe3)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/d77d1144fa33ee24ced91f8873f4a1d56567abe3/Palomar/Turau/Solution.lean)
- [Paper (PDF)](../papers/amnesiac-flooding/paper.pdf) · [LaTeX source](../papers/amnesiac-flooding/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/d77d1144fa33ee24ced91f8873f4a1d56567abe3/results/amnesiac-flooding/audit.md)
- [Public Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000065&version=1)
- [Registry verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/45904881660)

## Original source and attribution
- [Amnesiac flooding counterexample and infinite family](https://github.com/n1stal/conjecture-lab/tree/a282890470a9900a0eb3822227b7c49d31a42d45/results/amnesiac-flooding) (Proofs/Amnesiac.lean and Proofs/AmnesiacFamily.lean in the same pinned tree)
- [Analysis of Amnesiac Flooding](https://arxiv.org/abs/2002.10752v4) (Definition 1 and Section 8)

## External citations received
- [The exact radius bound for multi-source amnesiac flooding and Turau’s conjecture, Scott Schubr, 2026 (Zenodo preprint)](https://doi.org/10.5281/zenodo.24578019) (verified 2026-12-20). Reference [4] names J. Nistal and Section 1 credits the independent 24-vertex counterexample and the family for every k≥4; the preprint extends the problem to exact extremal radii. It also credits Blair’s independent work; not a claim of first discovery or peer review. [Original citation target](https://github.com/n1stal/conjecture-lab/tree/a282890470a9900a0eb3822227b7c49d31a42d45/results/amnesiac-flooding).
- [Amnesiac Flooding, Wolfram MathWorld](https://mathworld.wolfram.com/AmnesiacFlooding.html) (verified 2026-12-20). MathWorld describes Nistal’s formalized counterexamples for every k≥4 and cites the Palomar record directly. External reference, not peer review. [Original citation target](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000065&version=1).
- [An infinite family against Turau’s flooding inequality, AI Proof Watch assessment](https://aiproofwatch.com/updates/a-counterexample-and-infinite-family-for-turau-s-amnesiac-flooding-con-3498c0de) (verified 2026-12-20). The source-based assessment cites the versioned Palomar entry and links the pinned proof materials. External reference, not peer review. [Original citation target](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000065&version=1).

## Lean declarations

- `ConjectureLab.TurauSubmission.conjecture_false`
- `ConjectureLab.TurauSubmission.concrete_counterexample`
- `ConjectureLab.TurauSubmission.infinite_family`

## Cite this result

```bibtex
@misc{nistal2026amnesiacflooding,
  author = {Nistal, Jaime},
  title = {{A counterexample and infinite family for Turau's amnesiac flooding conjecture}},
  year = {2026},
  url = {https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000065&version=1},
  note = {Conjecture Lab, source commit d77d1144fa33ee24ced91f8873f4a1d56567abe3; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
