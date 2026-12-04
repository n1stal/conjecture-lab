# Frankl's conjecture for one disjunction per antecedent

Complete affirmative answer to Timothy Gowers' explicit 2016 question
in FUNC3, with a stronger inequality on every minimal nonempty satisfying
core. This is not a resolution of unrestricted Frankl.

The exact endpoint uses the actual finite family of ALL satisfying sets:
HornSingle.gowers_one_disjunction, with true neighbor constraints and
nonempty support; HornSingle.original_gowers_question for the literal
nonempty-disjunction setting; and HornSingle.minimal_core_balance.

Four Lean modules passed strict staged and fresh isolated replay, all
four object hashes byte-identical. No numerical sweep, placeholder or
conditional theorem. Standard three axioms only. The accompanying
three-page PDF gives the human proof and an equivalent short argument.

Toolchain: Lean 4.36.0; mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
For a new project environment with the specified toolchain and public
dependency available:

    lake update
    lake exe cache get
    lake build
    lake env lean -DwarningAsError=true lean/HornSingleMain.lean

For a strict serial replay with already built pinned mathlib objects:

    python check-group.py --all --out /path/to/new/empty/output \
      --lean /path/to/lean --packages .lake/packages

check-group.py is a portable adaptation of the guarded serial procedure;
the actual checked command was verification/actual-check-one.py once
per module. The latter records the original build environment. The
verification directory contains the actual successful logs and fresh
transcript; no compiled objects need be distributed.

See PROOF-AND-PRIORITY.md for the exact original question, prior credit,
proof details, and bounded priority search. The additional two-disjunction
equivalence in the paper is mathematical context, not part of the
certified endpoint. All four Lean sources are provided unchanged.
