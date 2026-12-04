# Actual Wigner–Husimi sharp multimode disproof
Private source-only registry-format port. The underlying 21-module
actual theorem was strictly verified in staged and fresh separate
source directories: for every integer m≥3 there exists a normalized
pure wavefunction on R^m with finite physical Wigner and Husimi
observations strictly violating the sharp coefficient (8π)^(-m).

The independently duplicated Challenge/Solution theorem uses only raw
physical formulas, with local let-bindings to name actual position and
phase-space integrals. Challenge imports only Mathlib and has one
intentional hole. Solution changes the goal definitionally to both
original checked endpoints. The 21 original proof bodies are
unchanged apart from local module import prefixes. See ORIGINAL-README,
fresh replay log, independent semantic audit, and the math-first paper.

This is the sharp extension in Gagatsos arXiv:2611.30969v1 Section VII(iii),
not a claim to settle the single-mode conjecture or the sharp two-mode
inequality. Other mathematical companions in the paper remain distinct
from these formal endpoints. The new port itself has not yet been
compiled or run through the official comparator; no registration or
external publication is authorized by this package.

After authorization, with exact pinned dependencies built:
  F19_OBJECT_DIR=NEW_EMPTY_OUTPUT LEAN_DEPS_PATH=... python3 replay.py
  F19_OBJECT_DIR=... LEAN_DEPS_PATH=... python3 compare.py
