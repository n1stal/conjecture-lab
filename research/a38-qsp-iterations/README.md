# Two exact obstructions to zero-start symmetric quantum signal processing iterations

Jaime Nistal, Conjecture Lab. AI-assisted mathematical research and proof by OpenAI Codex.

This single grouped record gives negative answers to both global convergence questions in [Open Quantum Problems A38](https://openquantumproblems.com/p/A38), concerning Dong–Lin–Ni–Wang's original symmetric-QSP iteration algorithms. The full human-readable proof is `paper/paper.pdf` (source `paper/paper.tex`); the complete independently replayed proof source and logs are included.

## Results

1. **Undamped Newton:** for every ε>0 there is an even target polynomial of exact finite degree and sup norm below min(ε,1), whose uniquely defined first Newton update reaches physical response 1 at an interior evaluation point. The second true Jacobian linear system is inconsistent. No positive degree-independent uniform-norm ball can guarantee success of that original iteration.
2. **Fixed-point iteration:** there exists an even target of exact degree six, with a positive uniform admissibility margin, for which zero-start FPI stays a positive distance from every period representative of the normalized positive inside-root maximal solution. In fact no subsequence of the complete physical matrix polynomial converges pointwise to that maximal physical solution. The exact rational endpoint certifies a finite winding event; the physically nonmaximal-failure parameter exists on a connected admissible path and is not claimed to equal the rational endpoint. This does not assert residual divergence or rule out convergence to a different nonmaximal representation.

Neither result refutes line search, general adaptive globalization, or independently stable noniterative solvers. We credit published prior numerical FPI failures, and make no absolute priority or minimal-degree claim.

## Main checked endpoints

`original-lean/Solution.lean`: `A38.newton_failure_arbitrarily_small`

`lean/FPISolution.lean`: `A38FPI.fpi_failure_physical_maximal_degree_six`

`lean/FPIRawStatement.lean`: `A38FPIRegistry.palomar_fpi_result`, an independent literal raw existential statement using only the physical complex matrix recursion and unique Chebyshev synthesis map, bridged to the fully verified proof.

All three are ordinary-kernel verified with exactly `propext`, `Classical.choice`, `Quot.sound`. The isolated source-only replay checked all 13 unchanged original Newton modules and 50 new FPI modules, all warning-free. The 35 certificate modules cover all 554 integer steps; the direct-Horner Python generator regenerates them byte-for-byte. No proof-object files are needed or included. The earlier independently derived finite verifier is provided for comparison, not assumed by the formal proof. `replay/OBJECT-COMPARISON.txt` records the exact source and object hashes. The independent audits are included.

## Replaying

Use Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Set `LEAN` to the pinned executable and `MATHLIB_LEAN_PATH` to the colon-separated public dependency object directories (Mathlib and its pinned Lake packages only). The usual Mathlib cache includes `Mathlib.Analysis.SpecialFunctions.Trigonometric.Series`; if necessary restore it from the same pinned public source. On a Linux machine with sufficient free memory, run `bash fresh-replay.sh`. The tool checks one module at a time and stops if available RAM or process RSS exceeds its safety bounds; this is a resource safeguard, not an axiom.

To regenerate the finite integer certificates separately without overwriting the checked source, run:

```sh
mkdir -p regenerated-certs
python3 verify_scalar_direct.py --emit-lean --output-dir regenerated-certs
for p in regenerated-certs/FPICert*.lean; do cmp "$p" "lean/$(basename "$p")"; done
```

All 35 generated modules match the checked sources byte-for-byte. The Python code is an optional independent reproduction; Lean verifies the integer computations and their mathematical error bounds without reliance on Python.

The optional mathematical note in `supporting-mathematics/` is explicitly separate from the two proved main endpoints.

## Primary sources

- Dong, Lin, Ni and Wang, SIAM J. Sci. Comput. 46 (2024), A2951–A2971. [arXiv:2307.12468v1](https://arxiv.org/abs/2307.12468v1), Algorithm 3.1.
- Dong, Lin, Ni and Wang, *Infinite quantum signal processing*, Quantum 8 (2024), 1558. [arXiv:2209.10162v3](https://arxiv.org/abs/2209.10162v3), Algorithm 1 and Theorem 6.
- Wang, Dong and Lin, Quantum 6 (2022), 850. [arXiv:2110.04993v2](https://arxiv.org/abs/2110.04993v2), maximal complementary-factor convention.
- Lin, ICM Proceedings 2026, §9, [arXiv:2510.00443v2](https://arxiv.org/abs/2510.00443v2).
- Ni and Ying, *Fast Phase Factor Finding for Quantum Signal Processing*, [arXiv:2410.06409v2](https://arxiv.org/abs/2410.06409v2).

This record retains the original Newton source byte-for-byte and groups the companion rather than treating it as another unrelated result.
