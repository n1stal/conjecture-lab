module
public import UnanimousReflection

@[expose] public section
noncomputable section
namespace UnanimousNS
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]
lemma applyList_add {I:Type*}(A:I → Op H)(s:List I)(u v:H):
    applyList A s (u+v)=applyList A s u+applyList A s v := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [applyList,ih,map_add]
lemma applyList_smul {I:Type*}(A:I → Op H)(s:List I)(c:ℝ)(u:H):
    applyList A s (c•u)=c•applyList A s u := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [applyList,ih,map_smul]

/-- The actual signed unanimous Bell operator as a linear map of
the complete tensor or commuting-PVM ket. -/
def BellOp {n k:ℕ}(Q:PVMModel H n k):Op H where
  toFun v := ∑ a:Fin k,∑ x:Input n,paritySign x•Q.event x (constant a) v
  map_add' u v := by
    unfold PVMModel.event
    simp_rw [applyList_add,smul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    unfold PVMModel.event
    simp_rw [applyList_smul]
    simp_rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro x hx
    exact smul_comm _ _ _

lemma BellOp_sym {n k:ℕ}(Q:PVMModel H n k)(u v:H):
    ⟪BellOp Q u,v⟫_ℝ=⟪u,BellOp Q v⟫_ℝ := by
  change ⟪∑ a:Fin k,∑ x:Input n,paritySign x•Q.event x (constant a) u,v⟫_ℝ=
    ⟪u,∑ a:Fin k,∑ x:Input n,paritySign x•Q.event x (constant a) v⟫_ℝ
  simp_rw [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,Q.event_sym]

lemma Bell_score {n k:ℕ}(Q:PVMModel H n k):
    score Q.behavior=⟪Q.psi,BellOp Q Q.psi⟫_ℝ := by
  unfold score diag
  change (∑ x:Input n,paritySign x*(∑ a:Fin k,Q.prob x (constant a)))=
    ⟪Q.psi,∑ a:Fin k,∑ x:Input n,paritySign x•Q.event x (constant a) Q.psi⟫_ℝ
  simp_rw [Finset.mul_sum,inner_sum,real_inner_smul_right,Q.event_inner]
  rw [Finset.sum_comm]
  rfl

/-- For the actual local reflection matrices the signed input sum
factorizes into the tensor product of the two local measurement
differences, on each product-state vector. -/
lemma Bell_tensorConst {n:ℕ}(φ:LVec 3)(hφ:ldot φ φ=1)(v:Space n 3)(hv:‖v‖=1)
    (u:LVec 3):
    BellOp ((reflectionMatrices n φ hφ).model v hv) (tensorConst u)=
      ∑ a:Fin 3,tensorConst (n := n) (diffVec φ a u) := by
  apply PiLp.ext
  intro z
  change (∑ a:Fin 3,∑ x:Input n,paritySign x•
    ((reflectionMatrices n φ hφ).model v hv).event x (constant a) (tensorConst u)).ofLp z=
    (∑ a:Fin 3,tensorConst (n:=n) (diffVec φ a u)).ofLp z
  simp_rw [WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
  change (∑ a:Fin 3,∑ x:Input n,paritySign x*
    ((reflectionMatrices n φ hφ).model v hv).event x (constant a) (tensorConst u) z)=
    ∑ a:Fin 3,∏ i:Fin n,diffVec φ a u (z i)
  apply Finset.sum_congr rfl
  intro a ha
  simp_rw [tensorConst,event_tensor]
  change (∑ x:Input n,paritySign x*(∏ i:Fin n,
    ((reflectionMatrices n φ hφ).mat i (x i) a).mulVec u (z i)))=
    ∏ i:Fin n,diffVec φ a u (z i)
  rw [signed_input_product (fun i b => ((reflectionMatrices n φ hφ).mat i b a).mulVec u (z i))]
  apply Finset.prod_congr rfl
  intro i hi
  simp [reflectionMatrices,localVec,diffVec]

lemma phi_tensor_unit {n:ℕ}(φ:LVec 3)(hφ:ldot φ φ=1):
    ‖tensorConst (n := n) φ‖=1 := by
  have h := tensorConst_inner (n := n) φ φ
  rw [real_inner_self_eq_norm_sq,hφ,one_pow] at h
  nlinarith [norm_nonneg (tensorConst (n := n) φ)]

def phiKet {n:ℕ}(φ:LVec 3):Space n 3 := tensorConst φ
def reflectionBell {n:ℕ}(φ:LVec 3)(hφ:ldot φ φ=1):Op (Space n 3) := 
  BellOp ((reflectionMatrices n φ hφ).model (phiKet φ) (phi_tensor_unit φ hφ))
def fluctuation {n:ℕ}(φ:LVec 3)(hφ:ldot φ φ=1):Space n 3 := 
  reflectionBell φ hφ (phiKet φ)

lemma fluctuation_expansion {n:ℕ}(φ:LVec 3)(hφ:ldot φ φ=1):
    fluctuation (n := n) φ hφ=
      ∑ a:Fin 3,(2*φ a)^n•tensorConst (perpVec φ a) := by
  unfold fluctuation reflectionBell phiKet
  rw [Bell_tensorConst]
  apply Finset.sum_congr rfl
  intro a ha
  rw [diff_phi φ hφ,tensorConst_scale]

lemma phi_fluctuation_orth {n:ℕ}(hn:0 < n)(φ:LVec 3)(hφ:ldot φ φ=1):
    ⟪phiKet (n := n) φ,fluctuation φ hφ⟫_ℝ=0 := by
  rw [fluctuation_expansion]
  unfold phiKet
  simp_rw [inner_sum,real_inner_smul_right,tensorConst_inner,perp_orth φ hφ]
  simp [zero_pow hn.ne']

lemma Bell_perp_tensor {n:ℕ}(φ:LVec 3)(hφ:ldot φ φ=1)(b:Fin 3):
    reflectionBell (n := n) φ hφ (tensorConst (perpVec φ b))=
      (∑ a:Fin 3,(2*φ a*ldot (perpVec φ a) (perpVec φ b))^n)•phiKet φ := by
  unfold reflectionBell
  rw [Bell_tensorConst (n:=n) φ hφ (phiKet φ) (phi_tensor_unit φ hφ) (perpVec φ b)]
  simp_rw [diff_perp φ hφ,tensorConst_scale]
  rw [Finset.sum_smul]
  rfl

lemma fluctuation_self_orth {n:ℕ}(hn:0 < n)(φ:LVec 3)(hφ:ldot φ φ=1):
    ⟪fluctuation (n := n) φ hφ,reflectionBell φ hφ (fluctuation φ hφ)⟫_ℝ=0 := by
  -- The Bell action of every all-perpendicular product vector lies in the
  -- one-dimensional all-phi sector, orthogonal to the fluctuation.
  have he:reflectionBell (n := n) φ hφ (fluctuation φ hφ)=
      (∑ b:Fin 3,(2*φ b)^n*
        (∑ a:Fin 3,(2*φ a*ldot (perpVec φ a) (perpVec φ b))^n))•phiKet φ := by
    rw [fluctuation_expansion]
    simp_rw [map_sum,map_smul,Bell_perp_tensor,smul_smul]
    rw [Finset.sum_smul]
  rw [he,real_inner_smul_right,real_inner_comm,phi_fluctuation_orth hn φ hφ,mul_zero]

lemma reflectionBell_sym {n:ℕ}(φ:LVec 3)(hφ:ldot φ φ=1)(u v:Space n 3):
    ⟪reflectionBell φ hφ u,v⟫_ℝ=⟪u,reflectionBell φ hφ v⟫_ℝ := 
  BellOp_sym _ _ _

lemma fluctuation_norm_sq {n:ℕ}(hn:n%2=1)(φ:LVec 3)(hφ:ldot φ φ=1):
    ‖fluctuation (n := n) φ hφ‖^2=
      ∑ a:Fin 3,∑ b:Fin 3,
        if a=b then (4*(φ a)^2*(1-(φ a)^2))^n
        else -(4*(φ a)^2*(φ b)^2)^n := by
  rw [←real_inner_self_eq_norm_sq,fluctuation_expansion]
  simp_rw [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    tensorConst_inner,perp_gram φ hφ]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [←mul_pow,←mul_pow]
  by_cases h:a=b
  · subst b
    simp only [ite_true]
    apply congrArg (fun r:ℝ => r^n)
    ring
  · simp only [ite_eq_right h,zero_sub]
    have he:2*φ a*(2*φ b*(-(φ a*φ b)))= -(4*(φ a)^2*(φ b)^2) := by ring
    rw [he,show -(4*(φ a)^2*(φ b)^2)=(-1:ℝ)*(4*(φ a)^2*(φ b)^2) by ring,mul_pow,neg_one_pow_parity]
    simp [show n%2≠0 by omega]

#print axioms Bell_tensorConst
#print axioms fluctuation_norm_sq
#print axioms fluctuation_self_orth
end UnanimousNS
