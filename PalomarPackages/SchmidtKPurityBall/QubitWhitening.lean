module
public import QubitPhysicalBoundary
public import LocalContact
public import Mathlib.Analysis.Matrix.Order

@[expose] public section
open Matrix Complex Finset PPTBoundary
open scoped BigOperators Kronecker ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace QubitCollar
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
variable {B:Type*}[Fintype B][DecidableEq B]
def block (X:Matrix (Fin 2×B) (Fin 2×B) ℂ) (i j:Fin 2):Matrix B B ℂ:=fun p q=>X (i,p) (j,q)
theorem block_frame (W:Matrix B B ℂ) (X:Matrix (Fin 2×B) (Fin 2×B) ℂ) (i j:Fin 2):
  block (frame 1 W X) i j=W*block X i j*Wᴴ:=by
  ext p q
  simp [block,frame,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.conjTranspose_apply,ite_mul,mul_ite,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp
def whiten (A:Matrix B B ℂ):Matrix B B ℂ:=(CFC.sqrt A)⁻¹
theorem whiten_posdef {A:Matrix B B ℂ} (ha:A.PosDef):
  IsUnit (whiten A) ∧ whiten A*A*(whiten A)ᴴ=1:=by
  let S:=CFC.sqrt A
  have hs:S*S=A:=by simpa only [←sq] using CFC.sq_sqrt A ha.posSemidef.nonneg
  have hu:IsUnit S:=isUnit_of_mul_isUnit_left (hs ▸ ha.isUnit)
  have hdet:=S.isUnit_iff_isUnit_det.mp hu
  have hh:S.IsHermitian:=(CFC.sqrt_nonneg A).posSemidef.isHermitian
  refine ⟨Matrix.isUnit_nonsing_inv_iff.mpr hu,?_⟩
  change S⁻¹*A*S⁻¹ᴴ=1
  rw [hh.inv.eq,←hs,←Matrix.mul_assoc S⁻¹ S S,S.nonsing_inv_mul hdet,Matrix.one_mul,S.mul_nonsing_inv hdet]
theorem undo_bob (W:Matrix B B ℂ) (hu:IsUnit W) (X:Matrix (Fin 2×B) (Fin 2×B) ℂ):
    frame 1 W⁻¹ (frame 1 W X)=X:=by
  ext ⟨i,p⟩ ⟨j,q⟩
  change block (frame 1 W⁻¹ (frame 1 W X)) i j p q=_
  rw [block_frame,block_frame]
  have h1:=W.nonsing_inv_mul (W.isUnit_iff_isUnit_det.mp hu)
  have h2:Wᴴ*W⁻¹ᴴ=1:=by simpa [conjTranspose_mul] using congrArg Matrix.conjTranspose h1
  rw [←Matrix.mul_assoc W⁻¹,←Matrix.mul_assoc W⁻¹,h1,Matrix.one_mul,Matrix.mul_assoc,h2,Matrix.mul_one];rfl
/-- Every PPT-entangled qubit state with positive definite lower physical
block admits an explicit reversible positive Bob filter which whitens it.
Not an assumption that the incoming state has lower block I. -/
theorem physical_whitening (X:Matrix (Fin 2×B) (Fin 2×B) ℂ)
   (hx:X.PosSemidef) (hp:(HildebrandPhysical.pt X).PosSemidef) (he:¬Separable X) (ha:(block X 1 1).PosDef):
   let W:=whiten (block X 1 1)
   let Y:=frame 1 W X
   IsUnit W ∧ block Y 1 1=1 ∧ Y.PosSemidef ∧ (HildebrandPhysical.pt Y).PosSemidef ∧ ¬Separable Y:=by
  let W:=whiten (block X 1 1)
  obtain ⟨hu,hs⟩:=whiten_posdef ha
  refine ⟨hu,(block_frame _ _ _ _).trans hs,hx.mul_mul_conjTranspose_same _,?_,?_⟩
  · rw [pt_frame];apply hp.mul_mul_conjTranspose_same
  · intro h;apply he;rw [←undo_bob W hu X];exact frame_preserves_sep _ _ h
#print axioms physical_whitening
end
end QubitCollar
