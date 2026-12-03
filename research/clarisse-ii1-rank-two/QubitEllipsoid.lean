module
public import QubitSchur

@[expose] public section
open Matrix Complex Finset PPTBoundary
open scoped ComplexConjugate ComplexOrder BigOperators
namespace QubitCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {J:Type*} [Fintype J] [DecidableEq J]

theorem schur_plus (A S:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t:ℝ) (hA:Aᴴ*A=1) :
    aMat A T D t - bMat A S T t * (bMat A S T t)ᴴ =
      fromBlocks 0 0 0 (D - ((t:ℂ)^2 • (S*Sᴴ))-T*Tᴴ) := by
  unfold aMat bMat
  rw [fromBlocks_conjTranspose,fromBlocks_multiply,qfb_sub]
  simp only [conjTranspose_zero,conjTranspose_neg,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,conjTranspose_conjTranspose,zero_mul,mul_zero,zero_add,add_zero,
    neg_mul,mul_neg,neg_neg,smul_mul_assoc,mul_smul_comm,smul_smul,hA]
  congr 1
  all_goals ext i j; simp [Matrix.smul_apply,Complex.real_smul,pow_two,sub_eq_add_neg,add_assoc,hA, Matrix.one_apply] 
  ring

theorem zero_tail_psd (X:Matrix J J ℂ) :
    (fromBlocks (0:Matrix Unit Unit ℂ) 0 0 X).PosSemidef ↔ X.PosSemidef := by
  constructor
  · intro h;exact h.submatrix Sum.inr
  · intro h
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero (by simp) h.isHermitian
    · intro y
      simpa [Matrix.fromBlocks_mulVec,dotProduct,Fintype.sum_sum_type]
        using h.dotProduct_mulVec_nonneg (y ∘ Sum.inr)

def Kmat (A:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t:ℝ) : Matrix J J ℂ :=
  D-((t:ℂ)^2 • (A*Aᴴ))-Tᴴ*T
def Hmat (A S:Matrix J Unit ℂ) (T:Matrix J J ℂ) : Matrix J Unit ℂ := T*A-Tᴴ*S
def defect (A S:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t:ℝ) : Matrix Unit Unit ℂ :=
  1-Sᴴ*S-(Hmat A S T)ᴴ*(Kmat A T D t)⁻¹*Hmat A S T

theorem eMat_psd (A S:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t:ℝ)
    (hK:(Kmat A T D t).PosDef) [Invertible (Kmat A T D t)] :
    (eMat A S T D t).PosSemidef ↔ ((t:ℂ)^2 • defect A S T D t).PosSemidef := by
  let M:Matrix Unit J ℂ := -((t:ℂ) • (Hmat A S T)ᴴ)
  have hM:Mᴴ=-((t:ℂ) • Hmat A S T):=by simp [M]
  have he:eMat A S T D t=fromBlocks ((t:ℂ)^2 • (1-Sᴴ*S)) M Mᴴ (Kmat A T D t):=by
    rw [hM];simp [M,Hmat,Kmat,eMat,conjTranspose_sub,conjTranspose_mul]
  rw [he,Matrix.PosDef.fromBlocks₂₂ _ _ hK,hM]
  simp [M,defect,smul_mul_assoc,mul_smul_comm,smul_sub,smul_smul,pow_two]
  norm_cast

/-- On the actual bipartite matrix and its physical Alice partial transpose,
the two PSD tests are exactly the tail Schur block and the 1×1 ellipsoid
inequality. No third matrix positivity condition is suppressed. -/
theorem physical_ellipsoid_PPT_iff (A S:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t:ℝ)
    (hA:Aᴴ*A=1) (hK:(Kmat A T D t).PosDef) [Invertible (Kmat A T D t)] :
    ((qm (aMat A T D t) (bMat A S T t)).PosSemidef ∧
      (HildebrandPhysical.pt (qm (aMat A T D t) (bMat A S T t))).PosSemidef) ↔
    (D-((t:ℂ)^2 • (S*Sᴴ))-T*Tᴴ).PosSemidef ∧
      ((t:ℂ)^2 • defect A S T D t).PosSemidef := by
  rw [physical_qubit_schur,schur_plus _ _ _ _ _ hA,zero_tail_psd,schur_minus,eMat_psd _ _ _ _ _ hK]
#print axioms physical_ellipsoid_PPT_iff
end
end QubitCollar
