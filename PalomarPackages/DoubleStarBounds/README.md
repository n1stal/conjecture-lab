# Exact rounded bounds for double-star Cayley hosts

**Result:** complete affirmative answer to Fokam Souop–Bitjoka [Problem 1, §9](https://arxiv.org/html/2611.38607v1#S9) for all positive a,b, extending the source's finite check a,b≤150.

- [Written proof](PROOF.md)
- [Lean solution](Solution.lean)
- [Exact challenge statement](Challenge.lean)

Selected theorem: `DoubleStarBounds.rounded_bounds_equal`. Lean 4.36.0, pinned Mathlib. Run `lake build Solution`. Standard axioms only; the solution contains no sorry.

This is an unconditional formal proof of the original arithmetic question. The exact formula for the graph invariant η(D_{a,b}) follows as a mathematical corollary from the source's established geometric/group-theoretic bounds; those prior bounds are credited but not re-formalized here.

Research directed by Jaime Nistal, with OpenAI Codex AI coauthor/contributor.
