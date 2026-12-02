# Verification
Pinned Lean 4.36.0 and Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Only the selected theorem's statement in Challenge.lean is intentionally unproved.
Solution's exact reachable 38 modules were compiled with warnings treated as errors
from a separate clean directory. The selected theorem uses only the standard three
axioms. No native_decide, untrusted axiom, or sorry is used in the solution.
The standalone Challenge was separately compiled. Its complete recursive source-facing
definition and selected statement AST match the Solution modulo binder-name hygiene
and metadata, including generated local dependencies: 2,594,095 bytes SHA256
f887b53a3ba700d9019babc01ad50e535c1eacdd84f69d3d097c2a7cec56c94e.
Independent clean replay is recorded in INDEPENDENT_REPLAY.log.
The Python audit and certificate generation are optional untrusted aids; all acceptance
is from the exact Lean proofs of the coefficient formulas, graph, and certificate.
No remote/hosted verifier or human peer review has been claimed.
