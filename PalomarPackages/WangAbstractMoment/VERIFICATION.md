# Independent source verification

Fresh replay on December 2, 2026.

- Lean 4.36.0; Mathlib pinned to
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Complete fresh independent replay: **78/78 build instances passed**.
  The solution closure contains exactly 74 mathematical source modules
  and the Solution wrapper (75 compiled modules). The independent
  Challenge and two raw-AST probes add three instances. No cached local
  proof objects from the research tree were reused; only pinned
  upstream Mathlib objects were used.
- Every solution module built with warnings-as-errors for active
  diagnostics. The explicitly disabled style-only warnings and
  elaborator heartbeat settings are disclosed in README. No logical
  obligation was changed or suppressed.
- Selected theorem:
  `WangMomentSharp.wang_abstract_sharp_limit`.
  Lean reports precisely `propext`, `Classical.choice`, `Quot.sound`.
- The independent Challenge contains only Mathlib imports; there are
  no sibling source imports and no solution proofs reachable from it.
  Challenge has one intentional statement placeholder. The solution
  has no placeholders, proof oracle, custom axiom or numeric tolerance.
- The independently elaborated four actual model definitions and
  target statement have byte-identical raw AST probes, SHA256
  `badc6b9e88816149e7a775c1eca21948e4886def6d6b015a26bb4ca0c447d5ee`.
  The only source portability change is giving explicit names to two
  typeclass section binders in MomentOptimizer; all mathematical
  definitions and proof logic are unchanged.
- The actual official Lake comparator ran on complete independent
  Challenge and Solution exports. It passed recursive model comparison
  and the permitted-axiom gate and proceeded to the exported kernel
  verification phase. The local bubblewrap runtime could not create
  a loopback netlink socket, so that final subprocess did not launch.
  No exported-kernel success is claimed locally. The full strict Lean
  source replay above succeeded. See the exact transcript and both
  export hashes in `verification/Comparator-local.txt`.

To reproduce from the pinned dependencies, run `python3 verify.py`.
Use `python3 verify.py --compare` to run the official comparator as
well in a compatible environment. These are mechanical verification
checks, not human peer review.
