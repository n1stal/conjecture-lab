# Actual theorem crosswalk

Original [Paul Erdős, *Problems and results on polynomials and interpolation*, Approximation Theory, Bolyai 58 (1991), pp.253–261, printed p254 display (2)](https://old.renyi.hu/bolyai_archivum/58.PDF#page=255). This is the arbitrary-point-group arithmetic-mean almost-everywhere divergence question, distinct from the immediately following fixed Chebyshev everywhere question and the subsequent strange-behaviour perfect-set question. The adjacent Erdős–Halász paper and later Szili–Vértesi survey credit the Chebyshev case and raise the arbitrary-node extension.

Literal [CesaroBase.lean](source/CesaroBase.lean): `Domain=Set.Icc (-1:ℝ) 1`; `Row n=Fin n ↪ Domain` is an actual n-distinct-node row. `cardPoly` is Mathlib's actual Lagrange cardinal polynomial; `interpEval` is literal finite Lagrange interpolation evaluation. [UniCesaroFinal.lean](source/UniCesaroFinal.lean) defines `prefixSum` as the actual first-T row interpolation sum over Icc 1 T and `arrayMean` divides it by T. Actual strict interior property is `|node (X n) j|<1`.

Three exact terminal declarations in [UniCesaroFinal.lean](source/UniCesaroFinal.lean):
- `Erdos1991Cesaro.Uniform.exists_uniformly_bounded_array`: actual triangular array with all nodes strictly interior and uniform operator prefix bound K·T·‖f‖.
- `Erdos1991Cesaro.Uniform.erdos1991_uniform_cesaro`: there exists one actual array with interior nodes, and for EVERY continuous real f and positive epsilon, eventually for ALL x in the entire interval, |arrayMean X T f x−f x|<epsilon.
- `Erdos1991Cesaro.Uniform.erdos1991_no_universal_divergence`: there exists one actual array for which each f and each x has Tendsto arithmetic mean to f(x).

The actual witness construction uses finite determinant-weighted row laws, exact Cramer/moment identities, actual midpoint pool and smooth Fourier quadrature via pinned Mathlib Poisson summation, finite Abel kernel bounds, uniform perturbed cardinal estimates, and a finite high-even-moment simultaneous net selection. Dyadic full-prefix assembly and polynomial exactness plus Weierstrass approximation establish the terminal uniform result. No numerical proxy, independent abstract operator assumption, or countable probability premise replaces the actual array.
