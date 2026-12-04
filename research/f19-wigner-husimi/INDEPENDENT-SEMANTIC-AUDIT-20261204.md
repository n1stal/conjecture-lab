# Independent raw semantic audit — 4 December 2026

A separate research agent independently inspected the exact Lean source,
without running a duplicate compiler. **PASS**. This is an internal
mathematical/semantic audit, not an external referee report.

Audited hashes:
- Normalization.lean: 16d7ea4250795367c846fd185ea8e816a8931e91723efe9d35bbed6dafa4eeb5
- PhysicalModel.lean: 246e71c3b142cf01432f0e23322da323f5c2b11ac2d68e1c4fff907fa4352038
- SOURCE-SHA256.txt: f03caa6246f83359da7e3bf1c8a03eee5b70b8fbd9044988f3eb16cb7852230b

The exact model uses complex functions on Fin m → ℝ, actual product
Lebesgue measure, measurable square-integrable normalized waves, coherent
vacuum π^(−m/4), displacement phase p·(y−x/2), Husimi (2π)^(−m)
times the squared coherent overlap, and the literal cross-Wigner integral
π^(−m) ∫ exp(2ip·y) conjugate(f(x+y))g(x−y)dy. This agrees with
the source physical auto-Wigner convention (also invariant under
reversal of the integration variable and conjugation).

The observer integrability predicates and finite-sum/inner-square
integrability proofs rule out using totalized undefined integrals to
produce a spurious witness. The actual Gaussian transforms, translations
and phase integrals are proved from those definitions. The physical ratio
identity includes all factors.

The finite-separation theorem chooses R = 4L₀+M₀+1 from proved
L¹-small tails and phase averaging. It is a truly finite, positive
separation; it does not establish the particular numerical R=10^40.
Grouped real-conjugate Wigner pairs are exactly the original sum; radix
midpoint separation and disjoint slabs bound their interference.
The coherent sum has the rigorously derived norm upper bound. Arbitrary
vacuum padding multiplies the squared coherent norm by 4 per mode and
leaves the cross norm unchanged. Translations in the first (possibly
vacuum) coordinate are legitimate. Normalization derives nonzero L²
norm from positive Wigner mass by an actual almost-everywhere argument.

The endpoint genuinely covers every m≥3. No full single-mode, two-mode,
or general bilinear upper-bound theorem is claimed as Lean-verified.
The mathematical proof of the explicit finite R and the other paper
theorems were audited separately before this exact source development.

The independently audited mathematical manuscript before the formal-scope
update had SHA256 db437f7f96b1665708836341e26b321fcf24a1829e3efe6d57a69abe6805981b.
The final manuscript's only subsequent changes are its abstract's
formal-verification status and the explicit formal-scope subsection.
Mathematical proof sections and source credit are unchanged.
