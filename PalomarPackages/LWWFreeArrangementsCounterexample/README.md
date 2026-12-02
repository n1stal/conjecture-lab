# Free-arrangement chain characteristic counterexample

Negative answer to the exponent/graded-Jacobian-Betti determination question of Lazzaro–Wakefield–Weiss Problem 4.4. Two free rank-four arrangements with exponents (1,2,2,2) and identical minimal graded Jacobian ideal resolutions have second chain characteristic values 277 versus 269.

See PROOF.md for the complete mathematical argument and SOURCE_AUDIT.md for exact scope and novelty checks. The selected theorem is LWWFreeClaim.lazzaro_wakefield_weiss_problem_4_4 in Solution.lean. Challenge.lean contains only the intended placeholder. All support and solution modules are strictly kernel verified with Lean 4.36.0.

Reproduce via `lake exe cache get` and `lake build Solution`. The finite profile certificates use actual kernel-checked arithmetic; their generator is optional and no generated result is trusted without the Lean proofs.

Jaime Nistal directed the research. OpenAI AI agents derived and formalized it. No author endorsement or external peer review is claimed.
