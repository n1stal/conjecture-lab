# Verification receipt — 3 December 2026

**PASS.** Fresh isolated build of every one of the 55 exact Lean source modules from 22:57:30 to approximately 23:02:19 UTC. No reused project .olean files. The first 38 modules are the exact previously verified platypus/profile dependencies; 17 new modules implement the present cross-state theorem.

Toolchain: Lean 4.36.0, revision 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
Mathlib pin: fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Each source module was checked in dependency order with warningAsError=true, -j 1 and an explicit output file in a newly created isolated build directory, using only pinned dependency library directories. The optional memory guard was activated; the run completed in one pass. Full stdout/stderr: FRESH-REPLAY.log.

The canonical end theorem is PlatypusPPT.General.Cross.cross_operational_complete from CrossSolution.lean. Additional checked declarations include cross_root_formula, cross_distillable_exact, cross_distillable_strong_converse, cross_cost_exact, cross_cost_strong_converse, exact_irreversibility, goodApprox_prepare and OneWayScheme.PPT_channel. Their axiom prints, like every axiom print in the clean replay, show only propext, Classical.choice, Quot.sound. No error or warning lines, no sorryAx, no deliberate proof placeholders in the canonical source. Source-manifest verification passed byte-for-byte.

The independent source and operational-model audit passed in addition to the original mathematical and source audit. See the audit notes. The Umegaki Rains and relative-entropy results reproduced in the paper are independently mathematically audited, not in the Lean endpoint. No external review or comprehensive priority certification.

The nine-page A4 mathematical paper was compiled with Tectonic, with no error, warning, overfull or underfull diagnostics in the final TeX log. All nine final page renders were visually checked. The actual paper states the same operational model, includes the full mathematical derivations, and clearly separates the entropy-only scope from the kernel-verified theorem.

The separate Palomar-comparator wrapper is NOT part of this canonical verification. A source-only draft of that port is held pending its independent Challenge/ Solution and structural comparison checks.
