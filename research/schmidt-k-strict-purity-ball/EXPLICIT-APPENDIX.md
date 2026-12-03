# Explicit algebraic epsilon for the strict Schmidt-number ball

This optional appendix supplements the verified version-3 source package
without changing its five principal Palomar theorem signatures.

For each integer \(k\ge2\), \(\epsilon_k=\texttt{explicitEpsilon}\ k\)
is an explicitly defined positive real constant. The source strictly
verifies positivity and the full physical PSD-relative radius and absolute
purity statements with this precise constant. These are conservative lower
bounds, not an optimal-radius or practical quantitative sharpness claim.

Use the version-3 dependency closure for Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Compile
ExplicitCollarParameters.lean with the verified closure on LEAN_PATH,
using warningAsError=true. The three new endpoint axioms are exactly
propext, Classical.choice, Quot.sound.

Definitions:
- \(\rho_k=\texttt{projectionCollar}\ k\), the universal codimension-k
  projection collar from the preceding all-hole argument.
- For \(k\ge3\), \(D_k=4k^4+2k^2\), \(B_k=(1+8(k+1)^3)(1+8D_k)\),
  \(C'_k=6+2D_k+4(k+1)^3+16(k+1)^2+
  4D_k(1+8(k+1)^3)\).
- \(\zeta_k=\min(1/8,\rho_k^2/128)\), \(\delta_k=\zeta_k/2\),
  \(\eta_k=\min(1/1000,\delta_k/[33(k+1)])\),
  \(s_k=\texttt{gradientStep}(\texttt{entangledSeparableMargin}(\eta_k^2/2))\).
- \(\epsilon_k=\min\{1/8,1/(2B_k),\rho_k^2/16,
  \rho_k^2/(32C'_k),s_k\rho_k^4/2048\}\).
- For \(k=2\), \(K=\texttt{momentConstant}\ 4\),
  \(A_2=687+868(2+K)\), \(B_2=217(1+4K)\).
  \(\epsilon_2=\min\{1/8,\rho_2^2/16,\rho_2^2/(32A_2),
  \rho_2^4/(65536B_2)\}\).

The explicit algebraic smallness estimates replace the elementary
continuity choice in the principal theorem; the physical argument and
all other hypotheses remain unchanged. This is a supplemental kernel
verification, not separate publication, novelty, or human peer-review
claim.

