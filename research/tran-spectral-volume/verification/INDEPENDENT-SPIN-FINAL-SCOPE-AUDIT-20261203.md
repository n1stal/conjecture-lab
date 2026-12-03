# Independent final statement and manuscript audit (Spin)
3 December 2026 UTC. Mathematical/source-fidelity audit of the final Tran
volume package, not a duplicate Lean replay.

Reviewed hashes:
- `lean/VolumeFull.lean` 01e479b0d717240a1758273569ebc88c6c1aa36032fadff13b4815039b75de9d
- `paper/paper.tex` 7375d2c28f26c526dc2efa01d864921b9ddda1493daeb31cb6386d3cfd00f913
- Earlier exact mathematical manuscript e24ea80d77b3c7956b15386392fc1970dda0d292dc50fdbccfb42c98704644c7
  independently audited in `INDEPENDENT-SPIN-VOLUME-AUDIT-20261203.md`.

**Scope and result: PASS.** No material gap in the final theorem's meaning,
normalization, or proof alignment found. `VolumeFull.log` reports the
actual full theorem and CAS-ratio/ordered-volume lemmas with only standard
[propext, Classical.choice, Quot.sound] axioms; I did not rerun the heavy
formal replay.

- The physical dimension `physDim m n` is cardinality Fin m × Fin n = mn.
  `Phys m n` is the actual complex matrix over product indices. `diagState`
  uses a fixed bijection from labels to those indices. `absSep` quantifies
  every complex unitary orbit and uses `PPTBoundary.Separable`, the actual
  finite nonnegative mixture of product rank-one matrices (not a purity or
  spectral surrogate). `absPPT` quantifies every unitary orbit and the
  actual first-factor partial transpose followed by PSD. This is
  equivalent to Bob partial transpose PSD because the two partial
  transposes differ by full transpose, preserving PSD. Literal simplex gives
  nonnegative real eigenvalues and sum exactly one, so these are precisely
  the AS/APPT state spectra under unitary diagonalization.
- `spectralCAS` uses all pairwise inequalities α(x_r−x_s)≤x_s with
  α=(m−1)/2. `spectralCAS_ratio` checks positivity of every coordinate
  from normalized nonnegative trace one and equivalence to x_r/x_s≤
  (m+1)/(m−1). This is the established Kondra et al. CAS spectral
  characterization, used as source definition; the formal theorem is not
  purporting to re-prove their operational CAS characterization itself.
  The paper states that prior characterization explicitly.
- `Coords (D−1)` with completion inserting 1−sum as last coordinate is the
  full unordered trace-one eigenvalue chart. `simplex` is the exact
  nonnegative first-D−1 orthant truncated at sum≤1. Dividing `volume.real`
  of each subset by `simplexMass` gives uniform normalized Euclidean
  spectral volume: the affine embedding's common constant Jacobian
  sqrt(D) cancels. This is not matrix Hilbert–Schmidt volume.
- `VolumePermutation` proves orbit predicates invariant under relabeling
  using actual permutation unitaries and composition. Its affine
  coordinate permutation determinant absolute value one follows from
  mapping the compact positive-volume simplex onto itself. `VolumeChambers`
  proves literal ties proper affine hyperplanes null, the chamber cover
  exhaustive by sorting, overlap null by unique strict sorting, and finite
  measurable chamber measures. `VolumeFull` proves closed AS/APPT/CAS
  via arbitrary intersections of preimages under continuous complex
  matrix/orbit/PT maps and closed separable/PSD predicates. Therefore
  full vs descending chamber volume ratios equal D! factors cancel exactly.
- `VolumeChartAlgebra` and `VolumeChartMeasure` connect the literal
  eigenvalue chart to z_j=jg_j, z_D=Db. The affine injective linear part
  scales every preimage by common positive |det inverse|, and cone,
  nonnegativity, ordered, and unitary property preimages are exact. Thus
  no weighted-gap volume is silently reported as an eigenvalue volume.
- `full_uniform_spectral_volume_limits` asserts all three limits along
  n∈ℕ→∞ at each m≥2. Conditions n≥m are eventually true and used in
  transfer. `limitConstant` uses q=m choose 2, p=q+m, exactly q^q p^p/(q!p!).
- Paper's revised geometric argument checked from scratch: h_j head j,
  central q, tail D−j−m including negative entries; rates j(1+n),
  j+αD, (n−1)(D−j) positive; inverse slack w_D=D(b−B) and volume
  Jacobian product exact. There are q−1+p−1+1=m²−1 noncentral coordinates.
  On the stated good simplex region central mass≥1/2 for large D, hence
  L≥1/((m+1)D); each edge coefficient/rate≤2m/D gives M≤2m³c/D².
  B≥αL−M>0 and 8m²M²/L≤32 m⁸(m+1)c²/D³, exactly the threshold used.
  Uniform simplex coordinate tails via affine translation/dilation have
  measure (1−s)^{D−1}; both Bernoulli estimates and the union bound produce
  the stated two-step limit without any probability-model assumption.
- The revised stability proof with DAD instead of sqrt(D)A sqrt(D) is
  valid: Q=I−D, Q²≤Q, A−DAD=QA+DAQ; both norms bounded by
  sqrt(Tr A · Tr QA). Its last constant 2+3sqrt(2m)≤4m for m≥2.
- The finite head/tail factor ratio gives q^(q−1)/(q−1)! and
  p^(p−1)/(p−1)!, including q=1 case of empty head product. Their product
  equals the claimed expression. The paper uses exact source CAS volume
  formula as known, also derived geometrically here.
- Tran arXiv:2611.01492v1 §8's explicit asymptotics-relative-to-CAS
  alternative is answered; this is not exact finite volume or fixed m,n
  equality AS=APPT. No human peer review/novelty guarantee. Disclosure
  and citations are appropriately scoped.
