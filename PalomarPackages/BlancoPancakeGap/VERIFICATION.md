# Independent mechanical verification

Fresh verification, December 2, 2026.

- Lean 4.36.0; Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- 364 mathematical modules, Challenge, Solution, and two raw-AST probes:
  **368/368 source-built unique modules passed**. The elementary model
  `PancakePrefix` was additionally rebuilt from source in an independent
  Challenge-only environment (369 total build instances).
- Every solution/proof module built with active warnings treated as errors.
  Style-only linter settings are disclosed in README and source provenance.
  No cached project proof object files were reused from the working research
  tree; the output directory began with no compiled local modules. The
  resumed build retained only its own verified source-built outputs.
- The selected theorem is `Pancake.blanco_conjecture_5_1`.
  Its kernel-reported axioms are exactly `propext`, `Classical.choice`,
  and `Quot.sound`.
- The independently elaborated model and statement raw AST probes are
  byte-identical: SHA256
  `2fb47af98b3aebd86ab97483142cb882823016942ed44a12cd0ad421b56caee1`.
- Version 2 uses the same elementary model module in both independent
  environments. Challenge imports only this elementary module, not any
  spectral proof. This corrects development-version generated proof
  constant identity mismatch; all solution proof source is unchanged.
- The official Lake comparator on the complete independently exported
  environments passed the recursive definition comparison and permitted
  axiom gate; it proceeded to its exported-kernel check. The local
  bubblewrap runtime could not create a loopback netlink socket, preventing
  that final subprocess from starting. The separately invoked default
  kernel checker ran without a reported error before the cloud connection
  was lost; its final exit status could not be recovered. Thus the
  exported-kernel check remains unconfirmed locally. The complete strict
  source rebuild above succeeded. See the exact comparator receipt and
  export hashes in `verification/Comparator-local.txt`.
- Challenge contains a single intentional statement placeholder. No solution
  module imports Challenge or uses a proof placeholder, custom axiom,
  native decision oracle, or numerical tolerance.

The source hash manifest was checked and all final solution source changes
were replayed. To reproduce, run `python3 verify.py` from pinned dependencies.
Use `python3 verify.py --compare` to additionally invoke the actual official
comparator on independently built exports in a compatible environment.
These checks are formal mechanical verification, not human peer review.
