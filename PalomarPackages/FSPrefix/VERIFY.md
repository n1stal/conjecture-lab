## Replay and selected declaration

Pinned environment: Lean 4.36.0, Mathlib git revision
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. From this directory:

    lake update
    lake build Solution
    lake env lean -DwarningAsError=true Solution.lean

A clean independent replay compiled all 20 reachable source modules strictly,
including the final strengthened Solution.lean (SHA256
12e922ad4f776dc8fb442061d6aaa63ad9753a24874441f1b09a2842eeeda108).
Its selected theorem reports only propext, Classical.choice, Quot.sound.

Challenge.lean is a standalone protected statement importing only Mathlib.
It deliberately contains one sorry placeholder. No solution module imports it.
The ASTChallenge.txt and ASTSolution.txt files show the complete elaborated
source-facing definitions and selected theorem type, obtained with
`set_option pp.all true`, `#print FSPrefix.<definition>`, and
`#check FSPrefix.ferroni_schroeter_no_prefix`. They match byte-for-byte;
SHA256 5fbff900bb07076eb925cdf85e606498bf62125ac9f90d6f603529051d16b951.
The Challenge file was checked directly without the project path in LEAN_PATH.

The source modules use module/public import/@[expose] public section. The
package contains only source code, metadata and textual evidence, never cached
Lean objects, or the local dependency overlay. Use the pinned lake project to
obtain Mathlib and its transitive locked dependencies.
