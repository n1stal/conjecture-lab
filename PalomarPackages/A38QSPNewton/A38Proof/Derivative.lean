module
public import A38Proof.Sampling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.FunProp

@[expose] public section
open scoped BigOperators
open ContinuousLinearMap
namespace A38
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

def phaseCLM (m j:ℕ) : Phase m→L[ℝ]ℝ :=
  if h:j<m+1 then ContinuousLinearMap.proj ⟨j,h⟩ else 0

@[simp] theorem phaseCLM_apply (m j:ℕ) (φ:Phase m) :
    phaseCLM m j φ=extend φ j := by
  simp [phaseCLM,extend]
  split <;> rfl

theorem phase_diff (m j:ℕ) :
    Differentiable ℝ (fun φ:Phase m=>extend φ j) := by
  rw [show (fun φ:Phase m=>extend φ j)=phaseCLM m j by funext φ; simp]
  exact (phaseCLM m j).differentiable

theorem coords_diff (m n:ℕ) (θ:ℝ) :
    Differentiable ℝ (fun φ:Phase m=>(state n θ (extend φ)).a) ∧
    Differentiable ℝ (fun φ:Phase m=>(state n θ (extend φ)).b) ∧
    Differentiable ℝ (fun φ:Phase m=>(state n θ (extend φ)).c) := by
  induction n with
  | zero =>
    have h:=phase_diff m 0
    simp only [state]
    constructor
    · fun_prop
    constructor <;> fun_prop
  | succ n ih =>
    obtain ⟨ha,hb,hc⟩:=ih
    have h:=phase_diff m (n+1)
    simp only [state,pushZ,pushW]
    constructor
    · fun_prop
    constructor <;> fun_prop

theorem response_diff (m:ℕ) (θ:ℝ) :
    Differentiable ℝ (fun φ:Phase m=>response m θ (extend φ)) := by
  simp_rw [response_state]
  exact (coords_diff m m θ).2.1

theorem coeffMap_diff (m:ℕ) : Differentiable ℝ (coeffMap m) := by
  rw [coeffMap_from_samples m]
  apply (sampleInv m).differentiable.comp
  exact differentiable_pi.mpr (fun i=>response_diff m (sampleTheta m i))

def jac0 (m n:ℕ) (θ:ℝ) : Phase m→L[ℝ]ℝ :=
  ∑ j ∈ Finset.range (n+1), (2*Real.cos (2*(j:ℝ)*θ)) • phaseCLM m j

private theorem sin_phase_deriv0 (m j:ℕ) :
    HasFDerivAt (fun φ:Phase m=>Real.sin (2*extend φ j))
      ((2:ℝ) • phaseCLM m j) 0 := by
  have h := ((phaseCLM m j).hasFDerivAt (x:=(0:Phase m))).const_mul (2:ℝ)
  have hs:=h.sin
  simpa using hs

private theorem cos_phase_deriv0 (m j:ℕ) :
    HasFDerivAt (fun φ:Phase m=>Real.cos (2*extend φ j))
      (0:Phase m→L[ℝ]ℝ) 0 := by
  have h := ((phaseCLM m j).hasFDerivAt (x:=(0:Phase m))).const_mul (2:ℝ)
  have hc:=h.cos
  simpa using hc

theorem b_deriv0 (m n:ℕ) (θ:ℝ) :
    HasFDerivAt (fun φ:Phase m=>(state n θ (extend φ)).b) (jac0 m n θ) 0 := by
  induction n with
  | zero =>
    simpa [state,jac0] using sin_phase_deriv0 m 0
  | succ n ih =>
    let A : Phase m→ℝ := fun φ=>(pushW θ (state n θ (extend φ))).a
    have hA : DifferentiableAt ℝ A 0 := by
      obtain ⟨ha,_,hc⟩:=coords_diff m n θ
      unfold A pushW
      fun_prop
    have hAt : A 0=Real.cos (2*((n+1:ℕ):ℝ)*θ) := by
      simp only [A,extend_zero,state_zero,pushW]
      rw [show 2*((n+1:ℕ):ℝ)*θ=2*θ+2*(n:ℝ)*θ by push_cast; ring,Real.cos_add]
    have hs:=sin_phase_deriv0 m (n+1)
    have hc:=cos_phase_deriv0 m (n+1)
    have h := (hs.mul hA.hasFDerivAt).add (hc.mul ih)
    rw [show (fun φ:Phase m=>(state (n+1) θ (extend φ)).b)=
      (fun φ=>Real.sin (2*extend φ (n+1))*A φ+
        Real.cos (2*extend φ (n+1))*(state n θ (extend φ)).b) by rfl]
    convert h using 1
    simp only [extend_zero,Pi.zero_apply,mul_zero,Real.sin_zero,Real.cos_zero,zero_smul,
      one_smul,smul_zero,zero_add,add_zero,hAt,state_zero,smul_smul,jac0,Finset.sum_range_succ]
    simp only [mul_comm (2:ℝ),add_comm,add_left_comm,add_assoc]

theorem response_deriv0 (m:ℕ) (θ:ℝ) :
    HasFDerivAt (fun φ:Phase m=>response m θ (extend φ)) (jac0 m m θ) 0 := by
  simp_rw [response_state]
  exact b_deriv0 m m θ

theorem jac0_apply (m:ℕ) (θ:ℝ) (v:Phase m) :
    jac0 m m θ v=2*synth m v θ := by
  simp only [jac0,sum_apply,smul_apply,smul_eq_mul,phaseCLM_apply,synth]
  rw [Finset.mul_sum]
  rw [←Fin.sum_univ_eq_sum_range (fun j=>(2*Real.cos (2*(j:ℝ)*θ))*extend v j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [extend_val]
  ring

theorem sampleResponse_deriv0 (m:ℕ) :
    HasFDerivAt (sampleResponse m) ((2:ℝ) • sampleCLM m) 0 := by
  apply hasFDerivAt_pi''
  intro j
  have h:=response_deriv0 m (sampleTheta m j)
  have hd : (ContinuousLinearMap.proj j).comp ((2:ℝ) • sampleCLM m)=jac0 m m (sampleTheta m j) := by
    apply ContinuousLinearMap.ext
    intro v
    change 2*synth m v (sampleTheta m j)=jac0 m m (sampleTheta m j) v
    exact (jac0_apply m (sampleTheta m j) v).symm
  rw [hd]
  exact h

theorem coeffMap_deriv0 (m:ℕ) :
    HasFDerivAt (coeffMap m) ((2:ℝ) • ContinuousLinearMap.id ℝ (Phase m)) 0 := by
  rw [coeffMap_from_samples]
  have h:=(sampleInv m).hasFDerivAt.comp 0 (sampleResponse_deriv0 m)
  have hd : (sampleInv m).comp ((2:ℝ) • sampleCLM m)=
      (2:ℝ) • ContinuousLinearMap.id ℝ (Phase m) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [comp_apply,smul_apply,id_apply,map_smul,sampleInv_cancel]
  rw [hd] at h
  exact h

theorem coeffMap_zero (m:ℕ) : coeffMap m 0=0 := by
  apply synth_injective m
  intro θ
  rw [coeffMap_response,extend_zero,response_zero]
  simp [synth]

def synthCLM (m:ℕ) (θ:ℝ) : Phase m→L[ℝ]ℝ :=
   ∑ j, (Real.cos (2*(j.val:ℝ)*θ)) • ContinuousLinearMap.proj j

@[simp] theorem synthCLM_apply (m:ℕ) (θ:ℝ) (v:Phase m) :
    synthCLM m θ v=synth m v θ := by
  simp [synthCLM,synth,mul_comm]

/-- At a physical saturation, no exact Newton linear system can correct a
target that is strictly inside the admissible supnorm region. -/
theorem inconsistent_at_saturation (m:ℕ) (φ c:Phase m) (θ:ℝ)
    (hs:response m θ (extend φ)=1) (hc:synth m c θ<1) :
    ∀ v:Phase m, fderiv ℝ (coeffMap m) φ v ≠ c-coeffMap m φ := by
  intro v hv
  let G : Phase m→ℝ := fun x=>synthCLM m θ (coeffMap m x)
  have hdG : HasFDerivAt G ((synthCLM m θ).comp (fderiv ℝ (coeffMap m) φ)) φ :=
    (synthCLM m θ).hasFDerivAt.comp φ ((coeffMap_diff m φ).hasFDerivAt)
  have hmax : IsLocalMax G φ := by
    apply IsMaxOn.isLocalMax (s:=Set.univ)
    · intro x _
      simp only [G,synthCLM_apply,coeffMap_response,hs]
      exact le_trans (le_abs_self _) (response_abs_le_one m θ (extend x))
    · simp
  have hz:=hmax.fderiv_eq_zero
  rw [hdG.fderiv] at hz
  have hzv:=congrArg (fun L:Phase m→L[ℝ]ℝ=>L v) hz
  simp only [comp_apply,zero_apply,hv,map_sub,synthCLM_apply,coeffMap_response,hs] at hzv
  linarith

/-- Actual undamped coefficient-space Newton step. -/
def NewtonStep (m:ℕ) (c φ ψ:Phase m) : Prop :=
  fderiv ℝ (coeffMap m) φ (ψ-φ)=c-coeffMap m φ

theorem first_newton_step (m:ℕ) (c ψ:Phase m) :
    NewtonStep m c 0 ψ ↔ ψ=(1/2:ℝ) • c := by
  simp only [NewtonStep,coeffMap_deriv0 m |>.fderiv,coeffMap_zero,sub_zero,smul_apply,id_apply]
  constructor
  · intro h; funext j
    have h' := congrFun h j
    simp only [Pi.smul_apply,smul_eq_mul] at h' ⊢
    linarith
  · intro h; rw [h]; funext j; simp [Pi.smul_apply,smul_eq_mul]

#print axioms coeffMap_deriv0
#print axioms first_newton_step
#print axioms inconsistent_at_saturation
end
end A38
