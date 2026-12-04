module
public import UnanimousTensor
public import UnanimousLocal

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

def basisVec {d:ℕ}(a:Fin d):LVec d := fun s => if s=a then 1 else 0

def outerMat {d:ℕ}(u v:LVec d):Mat d := fun s t => u s*v t

lemma ldot_sym {d:ℕ}(u v:LVec d):ldot u v=ldot v u := by
  unfold ldot
  apply Finset.sum_congr rfl
  intro a ha
  ring
lemma ldot_basis {d:ℕ}(a:Fin d)(u:LVec d):ldot (basisVec a) u=u a := by
  unfold ldot basisVec
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hne;simp [hne]
  · simp

lemma ldot_sub_left {d:ℕ}(u v w:LVec d)(c:ℝ):
    ldot (fun a => u a-c*v a) w=ldot u w-c*ldot v w := by
  unfold ldot
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  ring
lemma ldot_sub_right {d:ℕ}(u v w:LVec d)(c:ℝ):
    ldot u (fun a => v a-c*w a)=ldot u v-c*ldot u w := by
  rw [ldot_sym u,ldot_sub_left,ldot_sym v u,ldot_sym w u]

lemma outer_sym {d:ℕ}(u:LVec d)(a b:Fin d):
    outerMat u u a b=outerMat u u b a := by unfold outerMat;ring

lemma outer_mul {d:ℕ}(u v w t:LVec d):
    outerMat u v*outerMat w t=ldot v w•outerMat u t := by
  ext a b
  simp only [Matrix.mul_apply,outerMat,Matrix.smul_apply,smul_eq_mul]
  unfold ldot
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma outer_action {d:ℕ}(u v w:LVec d)(a:Fin d):
    (outerMat u v).mulVec w a=u a*ldot v w := by
  unfold Matrix.mulVec dotProduct outerMat ldot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

def reflVec (φ:LVec 3)(a:Fin 3):LVec 3 := 
  fun s => basisVec a s-(2*φ a)*φ s

def perpVec (φ:LVec 3)(a:Fin 3):LVec 3 := 
  fun s => basisVec a s-φ a*φ s

lemma refl_sym (φ:LVec 3)(a b:Fin 3):reflVec φ a b=reflVec φ b a := by
  unfold reflVec basisVec
  by_cases h:a=b
  · subst b;rfl
  · simp [h,Ne.symm h]
    ring

lemma refl_orth (φ:LVec 3)(hφ:ldot φ φ=1)(a b:Fin 3):
    ldot (reflVec φ a) (reflVec φ b)=if a=b then 1 else 0 := by
  unfold reflVec
  rw [ldot_sub_left,ldot_sub_right,ldot_sub_right,ldot_basis,ldot_basis,ldot_sym φ,ldot_basis,hφ]
  unfold basisVec
  by_cases h:a=b
  · subst b;simp;ring
  · simp [h,Ne.symm h];ring

lemma perp_orth (φ:LVec 3)(hφ:ldot φ φ=1)(a:Fin 3):
    ldot φ (perpVec φ a)=0 := by
  unfold perpVec
  rw [ldot_sub_right,ldot_sym φ,ldot_basis,hφ]
  ring

lemma perp_gram (φ:LVec 3)(hφ:ldot φ φ=1)(a b:Fin 3):
    ldot (perpVec φ a) (perpVec φ b)=(if a=b then 1 else 0)-φ a*φ b := by
  unfold perpVec
  rw [ldot_sub_left,ldot_sub_right,ldot_sub_right,ldot_basis,ldot_basis,ldot_sym φ,ldot_basis,hφ]
  unfold basisVec
  by_cases h:a=b
  · subst b;simp
  · simp [h,Ne.symm h];ring

def localVec (φ:LVec 3)(x:Bool)(a:Fin 3):LVec 3 := 
  if x then reflVec φ a else basisVec a

lemma localVec_sym (φ:LVec 3)(x:Bool)(a b:Fin 3):localVec φ x a b=localVec φ x b a := by
  cases x
  · unfold localVec
    simp only [Bool.false_eq_true,ite_false]
    unfold basisVec
    by_cases h:a=b
    · simp [h]
    · simp [h,Ne.symm h]
  · simp [localVec,refl_sym]

lemma localVec_orth (φ:LVec 3)(hφ:ldot φ φ=1)(x:Bool)(a b:Fin 3):
    ldot (localVec φ x a) (localVec φ x b)=if a=b then 1 else 0 := by
  cases x
  · simp [localVec,ldot_basis,basisVec,eq_comm]
  · simpa [localVec] using refl_orth φ hφ a b

def reflectionMatrices (n:ℕ)(φ:LVec 3)(hφ:ldot φ φ=1):LocalMatrices n 3 3 where
  mat _ x a := outerMat (localVec φ x a) (localVec φ x a)
  sym _ x a s t := outer_sym _ s t
  idem _ x a := by rw [outer_mul,localVec_orth φ hφ,ite_eq_left rfl,one_smul]
  ortho _ x a b hab := by rw [outer_mul,localVec_orth φ hφ,ite_eq_right hab,zero_smul]
  complete _ x := by
    ext s t
    change (∑ a:Fin 3,localVec φ x a s*localVec φ x a t)=(1:Mat 3) s t
    have he : (∑ a:Fin 3,localVec φ x a s*localVec φ x a t)=∑ a:Fin 3,localVec φ x s a*localVec φ x t a := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [localVec_sym φ x a s,localVec_sym φ x a t]
    rw [he]
    change ldot (localVec φ x s) (localVec φ x t)=(1:Mat 3) s t
    rw [localVec_orth φ hφ,Matrix.one_apply]

def diffVec (φ:LVec 3)(a:Fin 3)(u:LVec 3):LVec 3 := 
  fun s => (outerMat (basisVec a) (basisVec a)).mulVec u s-
    (outerMat (reflVec φ a) (reflVec φ a)).mulVec u s

lemma refl_dot_phi (φ:LVec 3)(hφ:ldot φ φ=1)(a:Fin 3):
    ldot (reflVec φ a) φ= -φ a := by
  unfold reflVec
  rw [ldot_sub_left,ldot_basis,hφ]
  ring

lemma diff_phi (φ:LVec 3)(hφ:ldot φ φ=1)(a:Fin 3):
    diffVec φ a φ=(fun s => 2*φ a*perpVec φ a s) := by
  funext s
  unfold diffVec
  rw [outer_action,outer_action,ldot_basis,refl_dot_phi φ hφ]
  unfold reflVec perpVec
  ring

lemma diff_perp (φ:LVec 3)(hφ:ldot φ φ=1)(a b:Fin 3):
    diffVec φ a (perpVec φ b)=(fun s => 2*φ a*ldot (perpVec φ a) (perpVec φ b)*φ s) := by
  funext s
  unfold diffVec
  rw [outer_action,outer_action,ldot_basis]
  have hr:ldot (reflVec φ a) (perpVec φ b)=perpVec φ b a := by
    unfold reflVec
    rw [ldot_sub_left,ldot_basis,perp_orth φ hφ b]
    ring
  have hp:ldot (perpVec φ a) (perpVec φ b)=perpVec φ b a := by
    unfold perpVec
    rw [ldot_sub_left,ldot_basis]
    change _=(basisVec b a-φ b*φ a)
    have hh:ldot φ (fun s => basisVec b s-φ b*φ s)=0 := perp_orth φ hφ b
    rw [hh,mul_zero,sub_zero]
  rw [hr,hp]
  unfold reflVec
  ring

#print axioms reflectionMatrices
#print axioms diff_phi
#print axioms diff_perp
end UnanimousNS
