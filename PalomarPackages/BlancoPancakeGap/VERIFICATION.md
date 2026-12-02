# Independent mechanical verification

Fresh verification, December 2, 2026.

- Lean 4.36.0; Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- 364 mathematical modules, Solution, Challenge, and two raw-AST probes:
  **368/368 source-built unique modules passed** in two independent
  environments (366 solution closure, two standalone Challenge closure).
- Every solution/proof module built with active warnings treated as errors.
  Style-only linter settings are disclosed in README and source provenance.
  No cached project proof object files were reused from earlier research
  or release trees; the two output directories began with no compiled
  local modules.
- The selected theorem is `Pancake.blanco_conjecture_5_1`.
  Its kernel-reported axioms are exactly `propext`, `Classical.choice`,
  and `Quot.sound`.
- The independently elaborated model and statement raw AST probes are
  byte-identical: SHA256
  `a8ba33f9d60ec3d8cc764cc606c0747da76877873b41ea21d262decc5e825f3f`.
- Version 3 makes Challenge fully standalone, with only Mathlib imports.
  The same elementary model declarations are elaborated independently in
  Challenge and the solution's `PancakePrefix` module. Their public
  statement types are unchanged; only internal proof terms in
  `PancakePrefix` were rewritten explicitly to eliminate
  module-dependent tactic-generated auxiliary proof declarations.
  All other 363 mathematical proof modules are byte-identical to v2.
- The actual official Lake comparator on the complete independently
  exported environments passed recursive definition matching and permitted
  axiom checks, proceeding to the exported-kernel verification phase.
  Local bubblewrap could not create a loopback netlink socket, so the
  checker subprocess did not start. No exported-kernel success is
  claimed locally; the fresh strict Lean source rebuild above succeeded.
  See the exact transcript and both export hashes in
  `verification/Comparator-local.txt`.
- Challenge contains a single intentional statement placeholder. No solution
  module imports Challenge or uses a proof placeholder, custom axiom,
  native decision oracle, or numerical tolerance.

The source hash manifest was checked and all final solution source changes
were replayed. To reproduce, run `python3 verify.py` from pinned dependencies.
Use `python3 verify.py --compare` to additionally invoke the actual official
comparator on independently built exports in a compatible environment.
These checks are formal mechanical verification, not human peer review.
