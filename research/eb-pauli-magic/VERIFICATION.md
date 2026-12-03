# Verification record

3 December 2026, 15:26 UTC.

- 20/20 source modules passed a complete **fresh clean replay**, using a new temporary build directory and dependency-only LEAN_PATH. `-DwarningAsError=true` throughout.
- Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; Mathlib pinned `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Both full original-scope endpoints `EBMagic.eb_pauli_counterexample` and `EBMagic.explicit_eb_pauli_counterexample` use exactly `[propext, Classical.choice, Quot.sound]`.
- Exact integer verifier PASS.
- PDF: four A4 pages, rendered and visually inspected, no clipped or unreadable equations or table elements.
- Reproduction: `python3 exact_counterexample.py` and `cd lean; LEAN=/path/to/lean LEAN_DEPS_PATH=/path/to/mathlib/.lake/build/lib/lean:/path/to/other/dependency/.lake/build/lib/lean ./replay-clean.sh` (include each built dependency directory). See `SOURCE-SCOPE.md` for exact physical semantics.

## Key artifact SHA256

```text
8badc34d1ddbe85a4af098b0681fadff07649558b028fce773011ba9a8fd1a2a  PROOF.md
e0b412b202512fc800f453951614dee40b87737f31406541eb5028b96552c43c  SOURCE-SCOPE.md
facd00e5a3cc2c43fa96cf597f437d9fe70b0df8460446487d97c5f61ff6450c  exact_counterexample.py
66e15e24a79db39ad350fb260e7d0516902e8f3e7d866152d2946798d7f7775c  clean-replay.log
dec33c17d0cf98301e210c49e6948025d89bd224af0aada527bf24ee9f9f43d2  paper/paper.tex
80a3df35d56bb2e218b4466d512cda89d2da0b05b1da5d0225c9424c93cb83e2  paper/seed-table.tex
c392f6d4224f372b2451711cc7663f9415caedb7680682c159a0bb1c5a7f0f40  paper/paper.pdf
c359362d8bb35bfaff231b31715c8e8781e4e2d9f34ba0869451e4bcb59f24de  lean/Solution.lean
8951791ee1c9990525d547affa6557c294064b432c52e1a9c7a5824a241b6ccf  lean/modules.txt
00709d67fe3b29b3d04edf20e48416e67b69f91a5178b1c368ec8c6fb6070445  lean/replay-clean.sh

```
