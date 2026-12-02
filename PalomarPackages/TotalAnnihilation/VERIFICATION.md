# Fresh independent source verification (v2)

December 2, 2026, Lean 4.36.0 and Mathlib revision
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

- All **32/32** modules reachable from Solution compiled freshly in an
  empty isolated output directory, using only pinned upstream Mathlib
  dependencies, without research modules or workspace-local extensions
  on LEAN_PATH. All solution files used warnings-as-errors. The three
  selected declarations and the supplementary four-multiple-cycle theorem
  report only propext, Classical.choice and Quot.sound.
- The Mathlib-only Challenge compiled separately with three intentional
  statement placeholders and no solution imports.
- The Challenge and Solution probes compared raw type and value
  expressions of the model definitions (simpleTD, simpleAnn,
  fourNext, simpleHasFourCycle, simpleC4FreeCharacteristic) and all
  three selected theorem statements. They were byte-identical:
  SHA256 2cc5c100890049656c8c2c816024ddc26d542470c5e7792b21b71ef3c745be4c.
- Source portability changes are explicit universe and instance names
  and a public modulo-four cyclic successor, fourNext, written with a
  direct proof of the bound on its value. The proof in TDFourCycle
  verifies that fourNext i equals the original i+1 on Fin 4 by the four
  exact cases. This avoids an elaborator-generated private proof
  dependency and does not change the cycle predicate. Changed terminal
  files were recompiled strictly after these changes.
- The official Lake comparator ran with complete independent exports.
  It passed recursive definition alignment, three selected theorem
  statements and permitted-axiom gate, then attempted the default
  exported kernel. Local bubblewrap failed to create its loopback
  netlink socket, so that subprocess did not launch. See
  verification/Comparator-local.txt for the exact transcript. No
  hosted or exported-kernel success is claimed locally.
- A separate independent audit of the mathematical source before
  canonical binder normalization also passed 30/30 modules.

The source hashes are recorded in SOURCE_PROVENANCE.json. Run
python3 verify.py for the fresh source reproduction. Mechanical checks
do not constitute human peer review.
