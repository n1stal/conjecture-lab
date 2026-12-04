# Exact independent verification

Fresh isolated source-only replay completed 4 December 2026, 00:17 UTC.
All 23 local modules passed strict Lean checking (warnings as errors).
Lean 4.36.0, revision 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
Mathlib exact revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

Main endpoints:
- C19.fullLocals_born_eq
- C19.joint_physical_collision_all_h

Each depends on exactly the usual foundational axioms propext,
Classical.choice, Quot.sound. No new axioms, sorry, admit, numeric oracle,
or surrogate law assumption. 2,993 Lean source lines in 23 modules.

The fresh replay log and per-module logs are included, together with exact
module source hashes. No compiled project artifacts are needed or included.
Independent mathematical and raw Lean semantic audit documents included.

Main endpoint SHA256:
517064b751d134ea3b2a000ad9231df3d0f6bfc64d15b0c25e44a50166ab44b4
Fresh replay log SHA256:
8c894d9ffd21a7698e6ee1caf0c7c98c06ea3f04e76ad9fa286bce295105cd54

Math-first PDF rendered from paper.tex using Tectonic and every page was
visually inspected. 14 pages, no TeX overfull boxes or warnings.
Mathematical companion results beyond all-h full-rank physical collisions
are audited mathematics, not yet Lean-kernel-verified.
