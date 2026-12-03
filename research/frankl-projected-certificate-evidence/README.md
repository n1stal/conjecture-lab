# Frankl projected-monotone certificate equivalence — Lean source

3 December 2026. Research notebook by Jaime Nistal, with Codex assistance.

**Not a proof of Frankl's one-half abundance conjecture.** This package proves a reformulation of every real universal abundance threshold, valid with either convention on excluding the empty row.

Main exact theorem: `FranklJoinImage.uniform_iff_projected_monotone` in `ProjectedMonotoneWF.lean`. It states that an ordinary universal abundance threshold c is equivalent to each nontrivial union-closed family H (on its actual ground) admitting one probability vector on coordinates which certifies c simultaneously for every isotone probability law on every masked join image of H. Intermediate exact theorem `FranklJoinImage.uniform_iff_projected_certificate_all` additionally exposes the all-upper-ideals formulation.

Lean pin: 4.36.0. Mathlib revision: fc4f59e577feb1a4956671bc04ac18aaaf8cd842. These sources use mathlib's standard geometric Hahn–Banach theorem and finite support arithmetic; the actual finite reduction and cardinality counts are formalized, not assumed.

From the package directory with the pinned toolchain, run:
```sh
lake update
lake exe cache get
lake env sh replay.sh
```
The replay builds all dependent modules into a fresh temporary directory. Warnings are treated as errors. The `#print axioms` commands at the ends of modules include all main interfaces. No generated OLean or package cache is included.

The associated proof note explains the cyclic rank-marker construction and its scope relative to Poonen's FC-family criterion and the Polymath discussion. No historical-priority claim is made.
