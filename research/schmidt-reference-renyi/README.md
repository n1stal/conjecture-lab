# Exact Rényi-index classification for sorted Schmidt reference states

Jaime Nistal, 4 Dec 2026. Mathematical exploration, proof development and formal verification assisted by OpenAI Codex. Private research package; no external submission implied.

## Result
For all genuine finite equal local qubit dimensions and all nonzero nonnegative decreasing Schmidt spectra, simultaneous computational-basis label permutations can never lower stabilizer entropy exactly at the integer orders α=2,3,… . Every other positive order has a normalized full-support strict counterexample. The explicit α=5/2 example uses two seven-qubit registers, actual rational proportional amplitudes 2^80+g, and the same swap of labels 2,3 on each party. The α=1 Shannon example uses two six-qubit registers.

The theorem refutes the broad all-orders claim of Liu–Cui, arXiv:2607.10714v2 Eq. (6). It does **not** solve the narrower α=2 unrestricted local-unitary conjecture of Sierant (arXiv:2609.13106v2) or the corresponding E27 catalogue problem. The integer positive direction is about paired permutations only.

## Formal declarations
- `E27.actual_cb_order_iff` and `E27.excluded_order_counterexample` (`AllIndices.lean`).
- `E27.explicit_fifth_counterexample` (fixed t=2^-80 in `NegativeExplicitFifth.lean`).
- `E27.fifth_physical_counterexample` and `E27.shannon_physical_counterexample`.
- `E27.actual_integer_sorting`.

The actual matrices in `PhysicalPauli.lean` are verified tensor products of one-qubit Paulis; ket normalization and local permutations are exact. `PhysicalMoment.lean` links literal physical expectations to Walsh moments; the Shannon branch checks normalization and quadratic cancellation. No unverified numerical optimizer or trusted external certificate is used.

## Reproduction
Use Lean 4.36.0, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its pinned upstream package dependencies. The package includes a serialized guard script in `lean/check-one.py`; set LEAN, MATHLIB_SOURCE, MATHLIB_LEAN_PATH to your installation (or set E27_PIN to the documented project-style pin folder). Choose an initially empty E27_OBJECTS and E27_LOGS directory and run `cd lean && python3 check-one.py all`. It invokes Lean with warningAsError=true, one thread, and checks each printed axiom list against propext, Classical.choice, Quot.sound. The guards are deliberately conservative (5.5 GiB start, peak RSS≤2.5 GiB, stop on sustained available memory below4 GiB). There are no extra axiom/sorry/admit/native_decide declarations.

The independent mathematical audit is in INDEPENDENT-SOURCE-AUDIT.md. The mathematical paper is in manuscript/paper.tex and paper.pdf. The final manifest records exact source, staged/isolated kernel objects and logs. No proof-bearing comparator is used.
