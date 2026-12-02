# Mechanical replay and scope

Lean 4.36.0; Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The two selected theorems are:

- `BraunQuestion.braun_question_5_3`: exact necessary-and-sufficient
  geometric representation of all fixed-dimensional accumulation laws
  (d ≥ 2) and explicit sequence realizing each model.
- `BraunQuestion.braun_question_5_3_interval_closure`: the accumulation
  set equals the closure of the explicitly defined finite integer-vertex
  laws with one continuous coordinate.

The package contains the complete original proof modules unchanged, and
fourteen new modules for the supplementary characterization and canonical
alignment. The independent Challenge contains the elementary definitions from
`BraunDefinitions` and `IntervalDefinitions` inline and imports only Mathlib,
not the solution, its sibling modules, or any proof module. The exactly two selected-statement placeholders in
Challenge are never used by any solution dependency.

The exact independent raw Lean expression-tree probes compare the
model definitions and both selected theorem types. Both selected theorems
use only `propext`, `Classical.choice` and `Quot.sound`.

To reproduce from the pinned dependencies:

```sh
lake update
lake exe cache get
python3 verify.py
# optional official comparator using full independent exports
python3 verify.py --compare
```

See `PROOF.md`, `INTERVAL_CLOSURE.md`, and `PRIOR_ART.md` for the
mathematical argument, its scope and prior credits. In particular the
supplement proves a closure, not that arbitrary accumulation points
have an exact one-dimensional interval representation. It is an
additional finite-data approximation criterion, not finite inequalities.

Formal proof verification is not human peer review.

## Recorded independent replay (December 2, 2026)

All 82 Solution closure modules (including its probe) and 2 independent
standalone Challenge closure instances passed fresh source-based builds, using the
strict warning-as-error setting for all except the intentional Challenge
placeholders. There are 84 unique modules, 84 total build instances. The
original mathematical sources were byte-for-byte unchanged. Raw AST logs
were byte identical, SHA256
`e5837b248189802ca3b0b9314e852154b7d5c0934db21957e9e3a2ab15dd76d9`.
Both selected theorem axiom reports are present in `verification`.

The official Lake recursive comparator on complete independent exports
(using the standalone inline Challenge, version 3)
passed the target/definition comparison and permitted-axiom gate, then
attempted the default exported kernel subprocess. The local bubblewrap
runtime could not create its loopback netlink socket, preventing that
subprocess from launching. The exact receipt and hashes are in
`verification/Comparator-local.txt`. The hosted exported-kernel verifier
remains a separate final gate; no claim of its acceptance is made here.
