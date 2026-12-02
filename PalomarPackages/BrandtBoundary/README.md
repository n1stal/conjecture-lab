# Boundary Brandt–Thomassé classification counterexamples

This package gives a negative answer to Question 5.4 of Łuczak,
Polcyn and Reiher (arXiv:2406.10745), also answering Li and Li's
Problem 4 (arXiv:2609.24097v1). It does not refute the strict
minimum-degree theorem or their four-colourability theorem.

- `BrandtBoundary.lean`: exact nine-vertex witness, unconditional
  maximality and degree constraints, and exclusion of all possible
  template orders.
- `BrandtFamily.lean`: all-multiples construction, including
  exclusion of twin-free templates of the relevant orders.
- `Challenge.lean`: standalone source-aligned statements with sorry
  only in the challenge theorem bodies.
- `Solution.lean`: proof of each challenge theorem.
- `PROOF.md`: mathematical proof and bounded dated priority search.

The solution uses only the standard Lean axioms propext,
Classical.choice and Quot.sound.
