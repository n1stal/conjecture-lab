# The inner-interference identity does not characterize physical Wigner functions
The actual three-packet continuous counterexample and independent raw
surface were strictly verified in Lean 4.36.0 (Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842). All seven modules passed a
fresh isolated source-only replay; every compiled artifact byte-identical.
See SOURCE-AUDIT.md and verification/ for exact receipts and scope.

Primary published question: Van Herstraeten–Cerf, Phys. Rev. A 112
062207 (2025), DOI 10.1103/1ftk-dm7l, Appendix B. The actual normalized
real phase function satisfies every point of the inner identity, and
its actual inverse Weyl quadratic value is −1 for a compact smooth test.
This is the full negative answer to that implication, not the Wigner
entropy conjecture or a finite-dimensional phase-space replacement.

The paper by Jaime Nistal discloses substantial AI-assisted work in
OpenAI Codex and credits the original cross formula and its published
antecedents. Arbitrary separated phase classification, trace-norm and
moment/Lp instability, and exact finite-Fock rigidity are mathematical
companions only; no separate Lean/public-priority claim is made.

Fresh verification:
  python replay.py --all --out NEW_EMPTY_OUTPUT --lean LEAN_BIN --packages PINNED_LAKE_PACKAGES
With only the four specifically named pinned Mathlib objects absent,
the optional --restore-cache step recompiles those exact source blobs
under the same RAM guard. No broad cache download required. Standard
lake build with pinned dependencies is also possible.
Default guard: available≥5.5GiB at start, sustained stop<4GiB,
peak RSS≤2.5GiB, 360s per module, Lean one thread.
