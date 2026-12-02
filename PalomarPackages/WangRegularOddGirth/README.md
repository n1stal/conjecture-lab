# Wang's sharp constant for regular graphs of large odd girth

The original source conjectures that, as the odd-girth lower bound goes to infinity along odd integers, the supremum of the normalized least-adjacency signless gap among finite regular graphs has sharp leading constant π². This solution establishes the exact limit on the source's graph class.

[Mathematical proof and attribution](PROOF.md). [Source paper](https://arxiv.org/abs/2610.05172v1).

The Lean declaration is `WangRegular.wang_regular_sharp_limit` in `Solution.lean`. The independent `Challenge.lean` contains only the source model and target statement; the solution does not import it. The theorem has no additional mathematical assumptions.

## Verify

Use Lean 4.36.0, the pinned Mathlib revision in `lakefile.toml`, and run:

    lake update
    lake exe cache get
    lake build Solution
    python3 verify.py

The verifier checks hashes, independently compiles the challenge and the full solution import closure, compares their elaborated source definitions and selected statement, and checks that the final theorem depends only on standard Lean axioms. This is intended as reproducible mechanical verification, not a claim of human peer review.
