# Wang's sharp abstract odd-moment constant

**Jaime Nistal, with OpenAI Codex.**

Source: Chen Wang, [*Asymptotic Spectral Bounds under Odd-Girth Constraints*](https://arxiv.org/abs/2610.05172v1), arXiv:2610.05172v1, §6.

For Wang's abstract finite-real-list moment relaxation, the optimal
supremum obeys

`gamma'_g = (1 + o(1)) log(g)^2 / g^3`

as odd g tends to infinity. The result improves the source's upper
constant 10/7 to match its already established lower constant 1.
It does not settle Wang's separate question about irregular graphs.

- [Complete mathematical proof](PROOF.md)
- [Detailed upper proof and source prerequisites](UPPER_PROOF.md)
- [Lower analytic construction](LOWER-ANALYTIC-PROOF.md)
- [Finite jump-list and root-count details](JUMP-AND-ROOT-COUNT-PROOF.md)
- [Exact source and lower asymptotic assembly](SOURCE-LOWER-ASSEMBLY.md)
- [Prior-art check](PRIOR_ART.md)

## Lean verification

The selected theorem is `WangMomentSharp.wang_abstract_sharp_limit`.
The source supremum is encoded directly, with `g=2n+1` and finite real
lists `Fin N → ℝ`, maximum/minimum indices, all odd moments
through g−2, and quadratic admissibility constraint. The standalone
[Challenge.lean](Challenge.lean) has only Mathlib imports. The full
proof is exposed by [Solution.lean](Solution.lean), with the source
definition in `MomentGammaModel.lean`.

The project pins Lean 4.36.0 and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake update
lake exe cache get
lake build Solution
python3 verify.py
```

The replay independently builds the exact source closure and the
standalone Challenge. The Challenge's single intentional placeholder
is never imported by the solution. No solution proof placeholder,
nonstandard axiom, native decision oracle or numerical tolerance is
used. The formalization neither asserts nor depends on the unproved
irregular-graph conjecture. Mechanical verification is not human peer review.

Some modules explicitly turn off style-only diagnostics for unused section
variables, simp arguments, or redundant tactic combinators; several raise
the elaborator heartbeat limit. All active warnings are treated as errors
during the replay. None of these settings changes proof obligations, the
kernel, or permitted axioms. The manifest records the only portability
change from the working source: explicit names for the Fintype and
DecidableEq binders in MomentOptimizer, so the independently elaborated
source-model raw syntax agrees byte-for-byte.
