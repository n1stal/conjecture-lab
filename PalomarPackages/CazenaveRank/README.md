# Cazenave Conjecture 6(iv), adjacency-rank inequality

Original: [Tristan Cazenave, arXiv:2611.03879v1, Section 7](https://arxiv.org/html/2611.03879v1#S7), the **second** clause of Conjecture 6(iv).

- [Written proof](PROOF.md)
- [Challenge](Challenge.lean) and [Solution](Solution.lean)
- [Comparator configuration](comparator.json) and [formalization metadata](formalization.yaml)
- [Integer certificates](PolyCert.lean), [residual degree-list certificate](SmallCert.lean), [independent Python replay](verify_certificates.py)

The solution is a universal theorem, not a fixed-order calculation. It derives a permutation cover from a nonsingular principal minor of the real adjacency matrix, proves the stronger bound for every order at least 55 analytically, and uses exact integer certificates for the fully quantified remaining orders. Small rank is handled algebraically. The Lean proof also shows that doubling the ordinary undirected edge-set sum gives the oriented-neighbor sum used in the proof.

## Reproduce

Use Lean 4.36.0 and the exact Mathlib revision named in `lakefile.toml` and `lake-manifest.json`. Install the dependencies with `lake update` (no pin changes) and populate the Mathlib cache as appropriate for your environment.

```sh
lake build Solution
lake env lean Solution.lean
python3 verify_certificates.py
lake comparator --config comparator.json
```

The challenge intentionally contains only the open statement placeholder; the solution does not import the challenge. For the solution the permitted axioms are propext, Classical.choice and Quot.sound.

Research and formalization by Jaime Nistal with Codex (AI collaborator).
