# Every partially entangled pure qubit pair requires more than one PR box

Jaime Nistal, 3 December 2026. AI-assisted mathematical research and formalization.

**Theorem.** For every 0 < q < 1, on the pure state (|00>+q|11>)/sqrt(1+q²), there exist finite sets of actual binary local projective measurements whose joint Born probability table cannot be simulated using arbitrary shared randomness and at most one Popescu–Rohrlich box, without communication. Local unitary equivalence and Schmidt decomposition yield the result for all pure two-qubit states strictly between product and maximally entangled.

The exact source problem is Nicolas Gisin, *Bell inequalities: many questions, a few answers*, arXiv:quant-ph/0702021v2 (2007), §III.C, question 2, p.5, published Springer (2009), [DOI](https://doi.org/10.1007/978-1-4020-9107-0_9). Earlier proofs applied only to weak entanglement; the 2014 review explicitly retained the intermediate case. The 2018 two-setting CHSH sufficiency result is compatible with this many-setting obstruction. See the precise prior-work audit. This does not solve the classical one-bit or two-PR-box simulation questions.

## Read
- [Five-page manuscript](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [Written proof](PROOF.md), [shorter latitude estimate](TELESCOPING-REFINEMENT.md), [source/priority audit](SOURCE-PRIORITY.md)
- [Independent mathematical audit](audit/INDEPENDENT-APPT-AUDIT-20261203.md) and [independent exact source/model audit](audit/INDEPENDENT-APPT-LEAN-ENDPOINT-AUDIT-20261203.md)

## Reproduce
The exact Lean endpoint is `AllPartialPR.all_partial_no_one_PR` in [PRSolution.lean](lean/PRSolution.lean), SHA-256 `0993bc382ee14f7c0233e489abcefb6e17c52c1ebafab4cd47a6ca43887d90f4`:

```lean
theorem all_partial_no_one_PR (q : ℝ) (hq : 0 < q) (h1 : q < 1) :
    ∃ N m : ℕ, 0 < N ∧ 0 < m ∧ ¬ OnePR (target q N m)
```

The code uses the ordinary complex Born probability table, physically valid finite qubit projectors, actual local Boolean PR wire maps, and finite convex mixtures (which exhaust arbitrary shared randomness in the finite scenarios). No numerical certificate or relaxation is substituted for the theorem.

Install `elan` and use the pinned `lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Then:

```sh
lake exe cache get
./replay-portable.sh
```

The [fresh strict replay](strict-replay.log) records all 11 individual source hashes and successful checks, from 21:54:07 to 21:55:01 UTC. Its endpoint's axioms are only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or `native_decide`. `lake build` is the standard package alternative. An independent standard-library check of finite wiring/geometry and exact rational physical Born values at q=3/4 is available with `python3 verify.py`; it is not needed to establish the universal Lean theorem.

Source/paper integrity: `sha256sum -c SHA256SUMS`. The public-facing proof and paper reflect the original exact audited argument and shorter telescoping latitude bound. The original math-audited file is preserved in `audit/PROOF-MATH-AUDITED.md`. The mathematical investigation and formalization used OpenAI Codex and related AI reasoning tools. This is an independently reproducible result, not a claim of peer review or of guaranteed world priority.
