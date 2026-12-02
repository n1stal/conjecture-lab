# Two negative-argument chromatic logarithm conjectures refuted

A single 95-vertex connected theta graph has a positive second
logarithmic derivative at −1/12, refuting Conjecture 2 and the upper
inequality of Conjecture 3 of Dong et al. (JGT 2021). Both original
questions are selected as literal Lean theorems. See PROOF.md for the
complete argument and SOURCE_AUDIT.md for prior work. The certificate is
kernel checked with standard Lean axioms only; Challenge.lean contains
the two deliberate statement placeholders, not solution proofs.

Build with Lean 4.36.0 and pinned Mathlib using lake build Solution.
The local targeted-cache replay is given by MODULES.txt and run.sh.
