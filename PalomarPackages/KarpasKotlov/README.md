# Exact independent source-only registry port

This is a source-only comparator draft, NOT a checked or submitted registry
package. The original exact six proof modules have already passed strict
fresh replay with byte-identical objects; they are copied here without
any change. Original archive SHA-256:
a31d5a66259d04faa261c21e28e0baca3cf2018317b8982693cca2c6e98768be.

Challenge.lean imports only official pinned Mathlib modules. It contains
independent, literal raw definitions of Boolean vertices, one-coordinate
edges, graph reachability, the surviving component and actual coordinate
faces. Those definitions match the original proof source text exactly,
and the sole intended placeholder is the challenge theorem proof.
Solution.lean imports the exact original proof and wraps the textually
identical statement. The comparator compares all seven raw definitions
and the one theorem with the standard three permitted axioms.

This fully addresses the FIRST of the two 2017 Karpas MathOverflow
conjectures (question 285963). It does not establish stronger
facet-connectivity in the second conjecture, a union-closed shadow
conjecture, or Frankl's half-frequency conjecture.

After a guarded compiler slot becomes available, build Challenge and
Solution separately with Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Run the exact comparator.
Do not submit or claim wrapper/registry verification before those gates.
