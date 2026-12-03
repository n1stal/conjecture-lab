# Two conjectures on the weight of simply rooted set families

Jaime Nistal, with substantial OpenAI Codex AI assistance; December 3, 2026.

This source-only package formalizes the two separate conclusions concerning Tom Eccles, *A stability result for the union-closed size problem*, arXiv:1311.2298, Section 7 (p. 19), 2013; journal DOI 10.1017/S0963548315000176. The literal statements were checked in the preprint; the final journal text was not independently compared. The proof is not a resolution of Frankl's union-closed sets conjecture.

- `EcclesConj1.conjecture_false`: the numbered root-count conjecture is false.
- `EcclesConj1.amplified_violation_exact`: for every c≥0, actual rooted families of 7·2^c rows violate the asserted weight inequality by exactly 2^c, i.e. m/7. Rootedness and cardinality are checked by `amplified_rooted` and `amplified_card`.
- `EcclesDimensionFree.PolygonFinal.original_dimension_free_literal`: the unnumbered dimension-free stability conjecture at the end of the same section holds, with ε=1/16 and δ=1/10000, for every finite simply rooted family, using the actual literal initial colex segment on the same ground.

A fresh isolated source-only replay has passed all 18 local modules. They were compiled with Lean 4.36.0, strict warning-as-error mode, with the exact ordinary axioms propext, Classical.choice, Quot.sound in all three final conclusions. No sorry, admit, custom axioms, native_decide, or external numerical verifier is used. The rational polygon proof does not depend on real logarithms, an external cube stability theorem, or any unverified premise. No claim of human peer review or exhaustive priority search.

## Reproduce

Requirements: Python 3, Lean 4.36.0/elan and mathlib at the pinned Git commit in `lakefile.toml`. From this directory:

    lake update
    lake exe cache get
    lake env python3 replay.py

The script starts from an empty temporary output directory, verifies the source manifest, compiles all 18 sources in the explicit topological order, rejects warnings and errors, checks the final printed axiom sets, and retains every log. Its independent output directory is printed at the end. It never loads any project-specific compiled objects from this package. The attached fresh-receipts directory records the successful complete fresh replay. No network access is needed for the replay itself after the pinned Mathlib cache is installed.

For an existing pinned complete Mathlib installation you may set LEAN_PATH (to its dependency .lake/build/lib/lean paths) and use `python3 replay.py --lean /path/to/lean`. The script checks Lean's version. If the system has a deliberately pruned Mathlib cache, obtain the missing Mathlib objects or use an ordinary full cache; in particular Mathlib.Data.Nat.BitIndices and Mathlib.Combinatorics.SetFamily.HarrisKleitman are genuine pinned public Mathlib modules, not included here.

The accompanying paper contains the mathematical argument and source attribution. Only the 18 actual verified module sources are included, rather than alternative drafts. See SHA256SUMS for exact hashes.
