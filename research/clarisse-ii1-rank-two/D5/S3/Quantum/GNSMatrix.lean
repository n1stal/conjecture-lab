module
/- Derived, with modifications, from the Omega Institute trureturing, Apache-2.0, pinned 421806efbc64ae57be75f35f051c07e8327d8b36. See THIRD_PARTY.md. -/
/- GID: D5/S3/Quantum/GNSMatrix
   generality: G
   mirror-B: D5/B/S3/Quantum/GNSMatrix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: Relate positive trace-one matrix weights to Hilbert-Schmidt norm squares. -/

public import OmegaImports

@[expose] public section

namespace D5.S3.Quantum.GNSMatrix

open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius
open Matrix

theorem frobenius_norm_sq_eq_trace {d : Type*} [Fintype d]
    (A : Matrix d d ℂ) :
    ((‖A‖ ^ 2 : ℝ) : ℂ) = Matrix.trace (Aᴴ * A) := by
  have hNorm : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    change ‖WithLp.toLp 2 (fun i => WithLp.toLp 2 (A i))‖ ^ 2 = _
    simp [PiLp.norm_sq_eq_of_L2]
  rw [hNorm, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_pow, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul']
  rw [Finset.sum_comm]


end D5.S3.Quantum.GNSMatrix
