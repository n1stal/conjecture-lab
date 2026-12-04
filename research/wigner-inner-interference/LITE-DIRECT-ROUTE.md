# Alternative minimal Fourier dependency route (source-only)

The frozen lean/ v2 draft uses Mathlib bundled Schwartz fibre inversion and
Schwartz convolution. The separate lean-lite/ directory contains the same
literal final counterexample with a lighter ordinary Fourier route. All
compact-wave, joint decay, strip-algebra, and endpoint identities are
unchanged mathematically. No compiler or cache download has run.

For a compact smooth joint kernel H(x,y), the existing exact derivative
decay proof gives both joint and each individual momentum-fibre L¹.
Rescaling gives 𝓕⁻(H_x) and 𝓕(H_x) L¹, hence stock
Continuous.fourier_fourierInv_eq applies. To compute the momentum convolution
there is no reason to import the bundled Schwartz convolution theorem:
expand ONLY the second inverse transform, and swap absolutely integrable
v/y integrals; the joint integrand modulus is |(𝓕⁻K)(v)|·|L(y)|,
integrable because both factors are L¹. The inner v integral is now exactly
ordinary inverse inversion K(y). The result is the same pointwise
cross-interference identity, followed by the same two scalar affine
substitutions as in the v2 source.

This removes imports of Mathlib.Analysis.Distribution.SchwartzSpace.Basic,
...Fourier, and Mathlib.Analysis.Fourier.Convolution, whose pinned objects
were absent at the last read-only cache inspection. The separate direct
FourierTransformDeriv and Inversion modules are still needed. Use whichever
route has lower memory footprint and exact strict replay; do not mix the
uncompiled source variants or claim verification yet.

The lite packet construction also uses the explicit real scalar
Real.smoothTransition(1−x²), equal to one at zero and zero when |x|≥1,
rather than the abstract ContDiffBump on a finite-dimensional inner
product space. Its smoothness is a stock theorem and the positivity of
the normalizing L² integral is elementary. This replaces the uncached
BumpFunction.InnerProduct import by the smaller SmoothTransition leaf,
while still giving genuine C∞ compact support.

Finally the lite decay proof now uses the already-cached ordinary
MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable and explicit
complex exponential derivative, not FourierTransformDeriv at all. The
three products needed for integration by parts are actual L¹ since
both compact vertical derivatives are L¹ and the unit-modulus phase
is bounded. Twice applying ∂_y against exp(ipy) yields
partial(dy(dy H))=(-ip)² partial(H). Thus the only directly missing
Mathlib source imports in lite are SmoothTransition and Inversion,
with their missing leaves PolynomialExp and PeakFunction respectively
at the latest read-only inspection. No compiler/cache operation.
