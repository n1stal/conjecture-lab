# Sharp optimal constant for k-connected inversion graphs

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For each k≥1, every k-connected inversion graph of order n has inversion count at least ((k+1)n−2k)/2, and K_{k,k} attains equality. Resolves the Theorem A constant in Problem 6.1, not its two other constants.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`734aad6d7473cf2268deacffbaeebeb7bbfa7f86`](https://github.com/n1stal/conjecture-lab/tree/734aad6d7473cf2268deacffbaeebeb7bbfa7f86)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/734aad6d7473cf2268deacffbaeebeb7bbfa7f86/PalomarPackages/VerkamaKConnected/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/734aad6d7473cf2268deacffbaeebeb7bbfa7f86/PalomarPackages/VerkamaKConnected/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46806773176)

## Original source and attribution
- [Problem 6.1, Theorem A](https://arxiv.org/html/2611.17237v1#S6)

## Statement and platform acknowledgements
- [The Omega Institute / trureturing](https://github.com/the-omega-institute/trureturing) — Reused finite Menger certificate implementation, with original attribution. The general connection constant proof is new; the dependency is preserved with Apache-2.0 credit.

## Lean declarations

- `VerkamaKConnected.result`
- `VerkamaKConnected.sharpness`

## Cite this result

```bibtex
@misc{nistal2026verkamaoptimalconnectivity,
  author = {Nistal, Jaime},
  title = {{Sharp optimal constant for k-connected inversion graphs}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/734aad6d7473cf2268deacffbaeebeb7bbfa7f86},
  note = {Conjecture Lab, source commit 734aad6d7473cf2268deacffbaeebeb7bbfa7f86; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
