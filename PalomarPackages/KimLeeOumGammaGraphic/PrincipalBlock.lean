module
public import PrincipalModel
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace GammaDelta
open Matrix Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {K I:Type*}[Field K][Fintype I][DecidableEq I]

/-- Matrices which are symmetric or skew-symmetric, allowing characteristic two. -/
def signedSymmetric {E:Type*} (A:Matrix E E K) : Prop :=
  ∃σ:K,σ*σ=1∧Aᵀ=σ•A

theorem inv_signed_transpose (P:Matrix I I K) (hP:P.det≠0) {σ:K}
    (hσ:σ*σ=1) (hPt:Pᵀ=σ•P) : (P⁻¹)ᵀ=σ•P⁻¹ := by
  rw [Matrix.transpose_nonsing_inv,hPt]
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,hσ,one_smul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP)]

theorem schur_signed_transpose {J:Type*}[Fintype J][DecidableEq J]
    (P:Matrix I I K)(Q:Matrix I J K)(R:Matrix J I K)(D:Matrix J J K)
    (hP:P.det≠0) {σ:K}(hσ:σ*σ=1)
    (hPt:Pᵀ=σ•P)(hQt:Qᵀ=σ•R)(hRt:Rᵀ=σ•Q)(hDt:Dᵀ=σ•D) :
    (D-R*P⁻¹*Q)ᵀ=σ•(D-R*P⁻¹*Q) := by
  rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul,hDt,hQt,hRt,inv_signed_transpose P hP hσ hPt]
  have hm : (σ•P⁻¹)*(σ•Q)=P⁻¹*Q := by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hσ,one_smul]
  rw [hm,Matrix.smul_mul,←Matrix.mul_assoc,smul_sub]

theorem det_schur (P:Matrix I I K)(Q:Matrix I (Fin 2) K)(R:Matrix (Fin 2) I K)(D:Matrix (Fin 2) (Fin 2) K)
    (hP:P.det≠0) : (Matrix.fromBlocks P Q R D).det=P.det*(D-R*P⁻¹*Q).det := by
  let := Matrix.invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr hP)
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]

theorem schur_diag_zero (P:Matrix I I K)(Q:Matrix I (Fin 2) K)(R:Matrix (Fin 2) I K)(D:Matrix (Fin 2) (Fin 2) K)
    (hP:P.det≠0) (j:Fin 2)
    (hdet : ((Matrix.fromBlocks P Q R D).submatrix (Sum.elim Sum.inl (fun _:Unit=>Sum.inr j))
      (Sum.elim Sum.inl (fun _:Unit=>Sum.inr j))).det = 0) :
    (D-R*P⁻¹*Q) j j=0 := by
  let Qj:Matrix I Unit K := fun i _=>Q i j
  let Rj:Matrix Unit I K := fun _ i=>R j i
  let Dj:Matrix Unit Unit K := fun _ _=>D j j
  have he : (Matrix.fromBlocks P Q R D).submatrix (Sum.elim Sum.inl (fun _:Unit=>Sum.inr j))
      (Sum.elim Sum.inl (fun _:Unit=>Sum.inr j))=Matrix.fromBlocks P Qj Rj Dj := by
    ext i k
    cases i <;> cases k <;> rfl
  rw [he] at hdet
  let := Matrix.invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr hP)
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv] at hdet
  have hzero := (mul_eq_zero.mp hdet).resolve_left hP
  rw [Matrix.det_unique] at hzero
  change D j j-(∑ k:I,(∑ l:I,R j l*P⁻¹ l k)*Q k j)=0 at hzero
  exact hzero

theorem schur_zero_of_principal_pattern
    (P:Matrix I I K)(Q:Matrix I (Fin 2) K)(R:Matrix (Fin 2) I K)(D:Matrix (Fin 2) (Fin 2) K)
    (hP:P.det≠0) (hs:signedSymmetric (Matrix.fromBlocks P Q R D))
    (hfull:(Matrix.fromBlocks P Q R D).det=0)
    (hborder:∀ j:Fin 2, ((Matrix.fromBlocks P Q R D).submatrix (Sum.elim Sum.inl (fun _:Unit=>Sum.inr j))
      (Sum.elim Sum.inl (fun _:Unit=>Sum.inr j))).det = 0) :
    D-R*P⁻¹*Q=0 := by
  obtain ⟨σ,hσ,ht⟩:=hs
  have hPt : Pᵀ=σ•P := by
    ext i j
    exact congrFun (congrFun ht (Sum.inl i)) (Sum.inl j)
  have hQt : Qᵀ=σ•R := by
    ext i j
    exact congrFun (congrFun ht (Sum.inr i)) (Sum.inl j)
  have hRt : Rᵀ=σ•Q := by
    ext i j
    exact congrFun (congrFun ht (Sum.inl i)) (Sum.inr j)
  have hDt : Dᵀ=σ•D := by
    ext i j
    exact congrFun (congrFun ht (Sum.inr i)) (Sum.inr j)
  let W:=D-R*P⁻¹*Q
  have hW : Wᵀ=σ•W := schur_signed_transpose P Q R D hP hσ hPt hQt hRt hDt
  have hdiag : ∀ j:Fin 2,W j j=0 := fun j=>schur_diag_zero P Q R D hP j (hborder j)
  rw [det_schur P Q R D hP] at hfull
  have hWdet : W.det=0 := (mul_eq_zero.mp hfull).resolve_left hP
  rw [Matrix.det_fin_two,hdiag,hdiag,zero_mul,zero_sub,neg_eq_zero] at hWdet
  have hrel : W 1 0=σ*W 0 1 := congrFun (congrFun hW 0) 1
  have hσ0 : σ≠0 := by intro h; rw [h,zero_mul] at hσ; exact zero_ne_one hσ
  have h01 : W 0 1=0 := by
    rcases mul_eq_zero.mp hWdet with h|h
    · exact h
    · rw [hrel] at h
      exact (mul_eq_zero.mp h).resolve_left hσ0
  have h10 : W 1 0=0 := by rw [hrel,h01,mul_zero]
  ext i j
  fin_cases i <;> fin_cases j
  · exact hdiag 0
  · exact h01
  · exact h10
  · exact hdiag 1

theorem explicit_kernel (P:Matrix I I K)(Q:Matrix I (Fin 2) K)(R:Matrix (Fin 2) I K)(D:Matrix (Fin 2) (Fin 2) K)
    (hP:P.det≠0) (hW:D-R*P⁻¹*Q=0) :
    ∃u v:I⊕Fin 2→K,(Matrix.fromBlocks P Q R D)*ᵥu=0
      ∧ (Matrix.fromBlocks P Q R D)*ᵥv=0
      ∧ u (Sum.inr 0)=1 ∧ u (Sum.inr 1)=0 ∧ v (Sum.inr 0)=0 ∧ v (Sum.inr 1)=1 := by
  let f : (Fin 2→K)→(I⊕Fin 2→K) := fun w=>Sum.elim (-(P⁻¹*ᵥ(Q*ᵥw))) w
  have hf : ∀w,(Matrix.fromBlocks P Q R D)*ᵥ (f w)=0 := by
    intro w
    rw [Matrix.fromBlocks_mulVec]
    funext i
    cases i with
    | inl i =>
      change (P*ᵥ (-(P⁻¹*ᵥ(Q*ᵥw))) + Q*ᵥw) i=0
      rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP),
        Matrix.one_mulVec,neg_add_cancel]
      rfl
    | inr i =>
      change (R*ᵥ (-(P⁻¹*ᵥ(Q*ᵥw))) + D*ᵥw) i=0
      rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
      have hEq : D=R*P⁻¹*Q := sub_eq_zero.mp hW
      rw [hEq,neg_add_cancel]
      rfl
  refine ⟨f (Pi.single 0 1),f (Pi.single 1 1),hf _,hf _,?_,?_,?_,?_⟩ <;> simp [f]

#print axioms schur_zero_of_principal_pattern
#print axioms explicit_kernel
end
end GammaDelta
