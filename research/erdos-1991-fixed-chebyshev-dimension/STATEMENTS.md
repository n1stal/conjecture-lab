# Exact formal statements

The definitions in the source use the actual Chebyshev roots cos((i+1/2)π/n) and literal Lagrange basis polynomials. The function is a genuine continuous map on [-1,1]; the arithmetic mean sums signed row evaluations at orders 1 through M, and only then divides by M.

In [FixedChebFinal.lean](source/FixedChebFinal.lean):

- `Erdos1991Cesaro.FixedCheb.fixed_chebyshev_local_full_dimension`: for every real continuous f and -1 ≤ v < w ≤ 1, the native Mathlib Hausdorff dimension of the subset of (v,w) where the fixed Chebyshev arithmetic means converge to f is 1.
- `Erdos1991Cesaro.FixedCheb.fixed_chebyshev_local_convergence_point`: such a convergence point exists in every such interval.

All 41 module receipts are in BUILD-RECORDS.tsv and raw/. Exact endpoint axioms are in FINAL-AXIOMS.txt. The source and receipts are independent of the designed-array uniform result; the countable-family corollary in the paper is not separately formalized.
