# Verification
Pinned Lean 4.36.0 and Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
All 47 reachable solution modules were rebuilt from source in a fresh directory with
warnings treated as errors. All three selected statements depend only on propext,
Classical.choice and Quot.sound. No sorry, native_decide or untrusted axiom occurs
in the solution.
The original 38-module proof also passed separate independent replay from another
research agent; its log and manifest are included without modification.
The v2 standalone Challenge compiles with exactly three intentional theorem sorries.
The complete recursively reachable model/type raw expressions, normalized only for
bound variable name hygiene and expression metadata, are identical on Challenge and
GeneralSolution: 3,096,832 bytes, SHA256
b3f33ca6b6fd447dd6acc3355d9d290b2bd2e7265e8c502c3be1afaec109364a.
All source arithmetic certificates use ordinary kernel decision procedures.
Python generation and two independent exact graph/polynomial audits are included
for reproducibility, but no Python result or external solver is trusted by Lean.
No hosted verifier or human peer review has been claimed.
