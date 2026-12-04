# Independent raw Lean statement audit, 4 December 2026 (UTC)

Audit by the distinct APPT research/audit worker, received 00:16 UTC.
This is a semantic scope audit, not a duplicate Lean compiler replay.
Exact audited `lean-draft/Solution.lean` SHA256:
`517064b751d134ea3b2a000ad9231df3d0f6bfc64d15b0c25e44a50166ab44b4`.

**PASS.** The reviewer inspected PhysicalPauli, PhysicalJoint,
ActualAmplification, GaussianModel, BornInvariant, GaussianRows, RowBorn,
RatioGrouping, BlochLaw, FactorizedSpectra, PermutedSpectrum, and Solution.

- The channel is the literal complex linear mixture of conjugations by the
  four Pauli matrices; normalized Choi built from input/output matrix units
  divided by two matches Yu–Kos Eq. 7 up to harmless index conventions.
- ActualCP quantifies each finite reference type and checks actual amplified
  block maps against positive semidefiniteness using I⊗Pauli actions; TP holds
  for every input matrix. Positive local probabilities imply positive-definite
  actual Choi matrices. The endpoint checks this explicitly.
- jointChoi is a literal tensor product on product-index words, not the
  sequential Choi composition. The tensor Bell change of basis has the actual
  product probability vector as spectrum. Strict trace-square inequality
  is strict physical joint purity inequality.
- Ginibre coordinates are independent standard real Gaussian coordinates
  divided by sqrt(2), giving circular complex entries of variance one.
  The raw matrix G M G*/2 is the source model at retained dimension two
  (scaled X covariance 1/D_A in Eqs. 10–12). The law maps the trace-weighted
  measure to the normalized matrix. Outputs are PSD trace one, the fallback
  has zero Born weight, and total mass is one.
- The diagonal marginal identity is only an intermediate result. Left
  unitary invariance and characteristic functions of all real Bloch
  projections, followed by the affine inverse on trace-one Hermitian
  matrices, give equality of the actual full matrix measure.
- The endpoint holds for every h≥2, with all h−1 sites except zero exactly
  identical, genuine full local/joint rank and different purity. It is
  not an abstract polynomial or numeric proxy.
- Source §VII explicitly raises the joint inverse proposal, not the already
  proved forward thermalization dynamics. Jinfu Gu's h=1 collision and D≥3
  exact identification are prior results and are credited. No all-ternary
  rank-profile classification or finite-copy tomography claim.

No semantic gap was found. The earlier independent mathematical audits
of the all-h theorem and the math-only companions remain separate.
