module
public import QubitProductFaces
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section
open Matrix Complex Finset PPTBoundary
open scoped ComplexConjugate ComplexOrder BigOperators
namespace QubitCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {J:Type*} [Fintype J] [DecidableEq J]
def qEquiv (J : Type*) : Fin 2 × J ≃ J ⊕ J where
  toFun p:=if p.1=0 then Sum.inl p.2 else Sum.inr p.2
  invFun u:=Sum.elim (fun j=>(0,j)) (fun j=>(1,j)) u
  left_inv:= by rintro ⟨i,j⟩;fin_cases i<;> rfl
  right_inv:=by rintro (j|j)<;> rfl
def qm (A B : Matrix J J ℂ) : Matrix (Fin 2 × J) (Fin 2 × J) ℂ :=
  (fromBlocks A B Bᴴ 1).submatrix (qEquiv J) (qEquiv J)
theorem pt_qm (A B:Matrix J J ℂ) :
    HildebrandPhysical.pt (qm A B)=qm A Bᴴ := by
  ext ⟨i,p⟩ ⟨j,q⟩;fin_cases i<;>fin_cases j<;>simp [HildebrandPhysical.pt,qm,qEquiv,Matrix.conjTranspose_conjTranspose]
theorem qm_psd (A B:Matrix J J ℂ) :
    (qm A B).PosSemidef ↔ (A-B*Bᴴ).PosSemidef := by
  let : Invertible (1:Matrix J J ℂ) := invertibleOne
  rw [qm,posSemidef_submatrix_equiv]
  simpa using (Matrix.PosDef.fromBlocks₂₂ A B (Matrix.PosDef.one : (1:Matrix J J ℂ).PosDef))
theorem physical_qubit_schur (A B:Matrix J J ℂ) :
    ((qm A B).PosSemidef ∧ (HildebrandPhysical.pt (qm A B)).PosSemidef) ↔
      (A-B*Bᴴ).PosSemidef ∧ (A-Bᴴ*B).PosSemidef := by
  simp only [pt_qm,qm_psd,conjTranspose_conjTranspose]

/-- Canonical singular Schur block: the Bob cutoff is a *single* coordinate.
Column matrices keep the finite complex inner product exact. -/
def C1 (v:J→ℂ) : Matrix J Unit ℂ := fun i _=>v i
def scalar1 (z:ℂ) : Matrix Unit Unit ℂ := fun _ _=>z
def bMat (A S:Matrix J Unit ℂ) (T:Matrix J J ℂ) (t:ℝ) : Matrix (Unit⊕J) (Unit⊕J) ℂ :=
  fromBlocks 0 (-((t:ℂ) • Aᴴ)) (-((t:ℂ) • S)) T
def aMat (A:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t:ℝ) : Matrix (Unit⊕J) (Unit⊕J) ℂ :=
  fromBlocks ((t:ℂ)^2 • (1:Matrix Unit Unit ℂ))
    (-((t:ℂ) • (Aᴴ*Tᴴ))) (-((t:ℂ) • (T*A))) D
def eMat (A S:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t:ℝ) :
    Matrix (Unit⊕J) (Unit⊕J) ℂ :=
  fromBlocks ((t:ℂ)^2 • (1-Sᴴ*S))
    (-((t:ℂ) • (Aᴴ*Tᴴ-Sᴴ*T))) (-((t:ℂ) • (T*A-Tᴴ*S)))
    (D-((t:ℂ)^2 • (A*Aᴴ))-Tᴴ*T)
theorem qfb_sub {a b : Type*} (A A':Matrix a a ℂ) (B B':Matrix a b ℂ) (C C':Matrix b a ℂ) (D D':Matrix b b ℂ) :
    fromBlocks A B C D - fromBlocks A' B' C' D'=
    fromBlocks (A-A') (B-B') (C-C') (D-D') := by
  ext (i|i) (j|j)<;>rfl
theorem schur_minus (A S:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t:ℝ) :
    aMat A T D t - (bMat A S T t)ᴴ * bMat A S T t = eMat A S T D t := by
  unfold aMat bMat eMat
  rw [fromBlocks_conjTranspose,fromBlocks_multiply,qfb_sub]
  simp only [conjTranspose_zero,conjTranspose_neg,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,conjTranspose_conjTranspose,zero_mul,mul_zero,zero_add,add_zero,
    neg_mul, mul_neg, neg_neg, smul_mul_assoc, mul_smul_comm, smul_smul, ←sq]
  congr 1
  all_goals simp [smul_sub, smul_smul, sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
  all_goals ext i j; simp [Matrix.smul_apply,Complex.real_smul,pow_two]

#print axioms physical_qubit_schur
#print axioms schur_minus
end
end QubitCollar
