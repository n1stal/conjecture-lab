module
public import NormingSpan
public import NormingRecovery

@[expose] public section
noncomputable section
namespace ErdosDiscreteNorm
open Finset Matrix
open scoped BigOperators Matrix

/-- The recovery matrix on original and auxiliary output slots, with only
original input columns. -/
def extendRecovery {N M : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Ambient N M) (Fin N) ℂ :=
  Sum.elim (fun i j=>if i=j then 1 else 0) A

def extractOriginal (N M : ℕ) : Matrix (Fin N) (Ambient N M) ℂ :=
  fun i => Sum.elim (fun j=>if i=j then 1 else 0) (fun _=>0)

def recoveryMatrix {N M : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Ambient N M) (Ambient N M) ℂ :=
  extendRecovery A * extractOriginal N M

@[simp] theorem extractOriginal_mulVec {N M : ℕ} (v : Ambient N M → ℂ) :
    (extractOriginal N M).mulVec v = fun i=>v (Sum.inl i) := by
  funext i
  change (∑ z:Ambient N M, extractOriginal N M i z*v z)=_
  rw [Fintype.sum_sum_type]
  simp [extractOriginal,ite_mul]

@[simp] theorem extendRecovery_mulVec_inl {N M : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (v : Fin N → ℂ) (i : Fin N) :
    (extendRecovery A).mulVec v (Sum.inl i)=v i := by
  change (∑ j:Fin N,(if i=j then (1:ℂ) else 0)*v j)=_
  simp [ite_mul]

@[simp] theorem extendRecovery_mulVec_inr {N M : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (v : Fin N → ℂ) (a : Fin M) :
    (extendRecovery A).mulVec v (Sum.inr a)=A.mulVec v a := rfl

@[simp] theorem recoveryMatrix_inr_col {N M : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (y : Ambient N M) (a : Fin M) :
    recoveryMatrix A y (Sum.inr a)=0 := by
  simp [recoveryMatrix,Matrix.mul_apply,extractOriginal]

@[simp] theorem recoveryMatrix_inl_col {N M : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (y : Ambient N M) (i : Fin N) :
    recoveryMatrix A y (Sum.inl i)=extendRecovery A y i := by
  simp [recoveryMatrix,Matrix.mul_apply,extractOriginal,mul_ite]

theorem extractOriginal_rowBound (N M : ℕ) :
    RowBound (extractOriginal N M) 1 := by
  intro i
  rw [Fintype.sum_sum_type]
  have h (j : Fin N) : ‖extractOriginal N M i (Sum.inl j)‖ =
      if i=j then (1:ℝ) else 0 := by
    by_cases hij : i=j <;> simp [extractOriginal,hij]
  simp only [extractOriginal,Sum.elim_inr,norm_zero,Finset.sum_const_zero,add_zero]
  change (∑ j:Fin N,‖extractOriginal N M i (Sum.inl j)‖)≤1
  simp_rw [h]
  simp

theorem extendRecovery_rowBound {N M : ℕ} {A : Matrix (Fin M) (Fin N) ℂ}
    {K : ℝ} (hA : RowBound A K) (hK : 1≤K) : RowBound (extendRecovery A) K := by
  intro y
  cases y with
  | inl i =>
    exact (rowBound_identity (Fin N) i).trans hK
  | inr a => exact hA a

theorem recoveryMatrix_rowBound {N M : ℕ} {A : Matrix (Fin M) (Fin N) ℂ}
    {K : ℝ} (hA : RowBound A K) (hK : 1≤K) : RowBound (recoveryMatrix A) K := by
  simpa only [recoveryMatrix,mul_one] using
    rowBound_mul (extendRecovery_rowBound hA hK) (extractOriginal_rowBound N M)
      (by linarith) (by norm_num)

theorem extendRecovery_reproduces {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (X : Submodule ℂ (Polynomial ℂ)) (A : Matrix (Fin M) (Fin N) ℂ)
    (hA : ∀ P:X, A.mulVec (sampleVec g nodes P) =
      fun a=>(P:Polynomial ℂ).eval (point g (gridAngle M a)))
    (P : X) :
    (extendRecovery A).mulVec (sampleVec g nodes P)=ambientVec (M:=M) g nodes P := by
  funext y
  cases y with
  | inl i => rw [extendRecovery_mulVec_inl,ambientVec_inl]
  | inr a =>
    rw [extendRecovery_mulVec_inr,hA P]
    rfl

theorem recoveryMatrix_fixes {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (X : Submodule ℂ (Polynomial ℂ)) (A : Matrix (Fin M) (Fin N) ℂ)
    (hA : ∀ P:X, A.mulVec (sampleVec g nodes P) =
      fun a=>(P:Polynomial ℂ).eval (point g (gridAngle M a)))
    {v : Ambient N M → ℂ} (hv:v∈X.map (ambientLinear (M:=M) g nodes)) :
    (recoveryMatrix A).mulVec v=v := by
  obtain ⟨P,hP,rfl⟩ := Submodule.mem_map.mp hv
  rw [recoveryMatrix,← Matrix.mulVec_mulVec,ambientLinear_apply,extractOriginal_mulVec]
  exact extendRecovery_reproduces g nodes X A hA ⟨P,hP⟩

/-- Any norming bound for a nonzero injectively sampled subspace is at least
one, without requiring that the constant polynomial belongs to it. -/
theorem normingBound_ge_one {N b : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (X : Submodule ℂ (Polynomial ℂ)) (hb : Module.finrank ℂ X=b)
    (hb0 : 0<b) (hbN:b≤N) (hinj:Function.Injective (fun P:X=>sampleVec g nodes P))
    (K : ℝ) (hK : NormingBound g nodes X K) : 1≤K := by
  have hX : X≠⊥ := by
    intro h
    rw [h,finrank_bot] at hb
    omega
  obtain ⟨P,hP,hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
  let p : X := ⟨P,hP⟩
  have hp0 : p≠0 := fun h=>hP0 (congrArg Subtype.val h)
  have hv0 : sampleVec g nodes p≠0 := by
    intro h
    apply hp0
    apply hinj
    have hz : sampleVec g nodes (0:Polynomial ℂ) = 0 := by
      funext i
      simp [sampleVec]
    change sampleVec g nodes (p:Polynomial ℂ) = sampleVec g nodes (0:Polynomial ℂ)
    rw [hz]
    exact h
  have hvpos : 0<‖sampleVec g nodes p‖ := norm_pos_iff.mpr hv0
  let i₀ : Fin N := ⟨0,by omega⟩
  have hprod : 0≤K*‖sampleVec g nodes p‖ :=
    (norm_nonneg _).trans (hK p (nodes i₀))
  have hn : ‖sampleVec g nodes p‖≤K*‖sampleVec g nodes p‖ :=
    (pi_norm_le_iff_of_nonneg hprod).mpr (fun i=>hK p (nodes i))
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hn) hvpos

end ErdosDiscreteNorm
