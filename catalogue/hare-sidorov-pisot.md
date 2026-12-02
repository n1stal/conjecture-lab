# Hare–Sidorov Conjecture 1.1: sharp bounds for conjugates of Pisot numbers

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** All three original intervals: for 1<q<2, every conjugate has modulus at least (√5−1)/2; for 2<q<3, at least the minimum root modulus of x⁴−3x³+x²−2x−1; for every integer m≥3 and m<q<m+1, at least (m+1−√((m+1)²−4))/2. Each bound is attained.

**Status:** Production mechanical verification passed; awaiting editorial review.
A registry listing is not independent human peer review.

**Immutable source:** [`e0ee6a5765de3b3b4145657eec94c40d8591ddb2`](https://github.com/n1stal/conjecture-lab/tree/e0ee6a5765de3b3b4145657eec94c40d8591ddb2)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/e0ee6a5765de3b3b4145657eec94c40d8591ddb2/PalomarPackages/HareSidorovFull/Solution.lean)
- [Paper (PDF)](../papers/hare-sidorov-pisot/paper.pdf) · [LaTeX source](../papers/hare-sidorov-pisot/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/e0ee6a5765de3b3b4145657eec94c40d8591ddb2/PalomarPackages/HareSidorovFull/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46802651978)

## Original source and attribution
- [Conjecture 1.1](https://arxiv.org/abs/2010.01511)

## Statement and platform acknowledgements
- [max-otc](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/arxiv-2010.01511.lean) — Original Lean statement author. The first and third clauses were proved in the original n1stal Codex PR; Conjecture Lab added the middle interval and sharpness of all three.
- [Left to Solve / Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/177647) — Source of the formal statement and original proof. Original proof submission.

## Lean declarations

- `HareSidorov.conj_1_1_full`
- `HareSidorov.sharpness_all_intervals`

## Cite this result

```bibtex
@misc{nistal2026haresidorovpisot,
  author = {Nistal, Jaime},
  title = {{Hare–Sidorov Conjecture 1.1: sharp bounds for conjugates of Pisot numbers}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/e0ee6a5765de3b3b4145657eec94c40d8591ddb2},
  note = {Conjecture Lab, source commit e0ee6a5765de3b3b4145657eec94c40d8591ddb2; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
