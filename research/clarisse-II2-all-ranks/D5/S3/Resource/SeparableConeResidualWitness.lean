module
/- Derived, with modifications, from the Omega Institute trureturing, Apache-2.0, pinned 421806efbc64ae57be75f35f051c07e8327d8b36. See THIRD_PARTY.md. -/
/- GID: D5/S3/Resource/SeparableConeResidualWitness
   generality: I
   mirror-B: D5/B/S3/Resource/SeparableConeResidualWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The unique separable matrix argmin is the cone projection and gives its canonical negative residual witness. -/

public import D5.S3.Resource.SeparableConeClosed

@[expose] public section

/- Search: current D5 supplies finite PSD tensor sums, their closedness and duality,
   and generic cone projection/Moreau decomposition; no matrix argmin binding was found.
   Pinned Mathlib supplies EuclideanSpace.equiv, PiLp.inner_apply, nonnegative conic
   hulls and the projection variational characterization. The coordinate companions
   below serve only this domain bridge; no matrix norm or inner-product instance is added.
   Classification: bind-only, atom-required-bridge; no escape witness. -/

namespace D5.S3.Resource.SeparableConeResidualWitness

open D5.S3.Resource.CompositeCones
open D5.S3.Resource.CompositeConeDuality
open D5.S3.Resource.EntanglementWitness (separableCone_zero separableCone_add separableCone_smul)
open D5.S3.Resource.SeparableConeClosed (isClosed_separableCone)
open scoped RealInnerProductSpace Kronecker ComplexOrder

noncomputable section
variable {m n : ℕ}

/-- Standard complex entry coordinates, carrying their existing real Hilbert structure. -/
abbrev EntrySpace (m n : ℕ) :=
  EuclideanSpace ℂ ((Fin m × Fin n) × (Fin m × Fin n))

def entryLinear : CompositeMatrix m n ≃ₗ[ℝ]
    (((Fin m × Fin n) × (Fin m × Fin n)) → ℂ) where
  toFun A ij := A ij.1 ij.2
  invFun v i j := v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Entries give a real linear equivalence continuous in both directions. -/
def entryEquiv : CompositeMatrix m n ≃L[ℝ] EntrySpace m n :=
  entryLinear.toContinuousLinearEquiv.trans
    (((EuclideanSpace.equiv _ _).toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv).symm

@[simp] theorem entryEquiv_apply (A : CompositeMatrix m n) (i j : Fin m × Fin n) :
    entryEquiv A (i, j) = A i j := rfl

/-- The metric is Hilbert--Schmidt, independently of the default matrix norm. -/
theorem entry_inner (S W : CompositeMatrix m n) :
    inner ℝ (entryEquiv S) (entryEquiv W) = pairing S W := by
  simp only [PiLp.inner_apply, Complex.inner]
  change (∑ ij : (Fin m × Fin n) × (Fin m × Fin n),
    (W ij.1 ij.2 * star (S ij.1 ij.2)).re) = _
  simp only [pairing, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, map_sum, RCLike.re_to_complex]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [mul_comm, Complex.star_def]


end
end D5.S3.Resource.SeparableConeResidualWitness
