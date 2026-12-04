module
public import UnanimousPVM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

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
set_option linter.style.haveILetI false

abbrev Space (n d:ℕ) := EuclideanSpace ℝ (Word n d)
abbrev Mat (d:ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev LVec (d:ℕ) := Fin d → ℝ

lemma space_inner {n d:ℕ}(u v:Space n d):⟪u,v⟫_ℝ=∑ z:Word n d,u z*v z := by
  simp [PiLp.inner_apply,Real.inner_apply,mul_comm]

/-- Literal tensor-local operation of a d-by-d real matrix on the
joint d^n-dimensional Euclidean ket, with all other coordinates
held fixed. -/
def locMat {n d:ℕ}(i:Fin n)(A:Mat d):Op (Space n d) where
  toFun v := WithLp.toLp 2 (fun z => ∑ b:Fin d,A (z i) b*v (Function.update z i b))
  map_add' u v := by
    apply PiLp.ext
    intro z
    change (∑ b:Fin d,A (z i) b*(u (Function.update z i b)+v (Function.update z i b)))=
      (∑ b:Fin d,A (z i) b*u (Function.update z i b))+
       (∑ b:Fin d,A (z i) b*v (Function.update z i b))
    simp_rw [mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    apply PiLp.ext
    intro z
    change (∑ b:Fin d,A (z i) b*(c*v (Function.update z i b)))=
      c*(∑ b:Fin d,A (z i) b*v (Function.update z i b))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    ring

lemma loc_apply {n d:ℕ}(i:Fin n)(A:Mat d)(v:Space n d)(z:Word n d):
    locMat i A v z=∑ b:Fin d,A (z i) b*v (Function.update z i b) := rfl

lemma loc_sym {n d:ℕ}(i:Fin n)(A:Mat d)(hs:∀ a b,A a b=A b a)
    (u v:Space n d):
    ⟪locMat i A u,v⟫_ℝ=⟪u,locMat i A v⟫_ℝ := by
  rw [space_inner,space_inner]
  simp_rw [loc_apply,Finset.sum_mul,Finset.mul_sum]
  have hL:(∑ p:Word n d×Fin d,A (p.1 i) p.2*u (Function.update p.1 i p.2)*v p.1)=
      ∑ z:Word n d,∑ b:Fin d,A (z i) b*u (Function.update z i b)*v z := Fintype.sum_prod_type _
  have hR:(∑ p:Word n d×Fin d,u p.1*(A (p.1 i) p.2*v (Function.update p.1 i p.2)))=
      ∑ z:Word n d,∑ b:Fin d,u z*(A (z i) b*v (Function.update z i b)) := Fintype.sum_prod_type _
  change (∑ z:Word n d,∑ b:Fin d,A (z i) b*u (Function.update z i b)*v z)=
    ∑ z:Word n d,∑ b:Fin d,u z*(A (z i) b*v (Function.update z i b))
  rw [←hL,←hR]
  apply Fintype.sum_equiv (swapCoord i) _ _
  intro p
  rcases p with ⟨z,b⟩
  change A (z i) b*u (Function.update z i b)*v z=
    u (Function.update z i b)*(A ((Function.update z i b) i) (z i)*
      v (Function.update (Function.update z i b) i (z i)))
  have h:Function.update (Function.update z i b) i (z i)=z := by
    funext j
    by_cases hj:j=i
    · subst j;simp
    · simp [Function.update_of_ne hj]
  rw [h,Function.update_self,hs b (z i)]
  ring

lemma loc_mul {n d:ℕ}(i:Fin n)(A B:Mat d)(v:Space n d):
    locMat i A (locMat i B v)=locMat i (A*B) v := by
  apply PiLp.ext
  intro z
  simp only [loc_apply,Function.update_self,Matrix.mul_apply]
  have hu(b c:Fin d):Function.update (Function.update z i b) i c=Function.update z i c := by
    funext j
    by_cases hj:j=i
    · subst j;simp
    · simp [Function.update_of_ne hj]
  simp_rw [hu,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro b hb
  ring

lemma loc_zero {n d:ℕ}(i:Fin n)(v:Space n d):locMat i (0:Mat d) v=0 := by
  apply PiLp.ext
  intro z
  simp [loc_apply]

lemma loc_one {n d:ℕ}(i:Fin n)(v:Space n d):locMat i (1:Mat d) v=v := by
  apply PiLp.ext
  intro z
  rw [loc_apply,Finset.sum_eq_single (z i)]
  · simp [Matrix.one_apply,Function.update_eq_self]
  · intro b hb hne
    simp [Matrix.one_apply,Ne.symm hne]
  · simp

lemma loc_sum {A:Type*}[Fintype A]{n d:ℕ}(i:Fin n)(P:A → Mat d)(v:Space n d):
    (∑ a:A,locMat i (P a) v)=locMat i (∑ a:A,P a) v := by
  apply PiLp.ext
  intro z
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  change (∑ a:A,locMat i (P a) v z)=locMat i (∑ a:A,P a) v z
  simp_rw [loc_apply,Matrix.sum_apply]
  change (∑ a:A,∑ b:Fin d,(P a) (z i) b*v (Function.update z i b))=
    ∑ b:Fin d,(∑ a:A,P a (z i) b)*v (Function.update z i b)
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

lemma loc_commute {n d:ℕ}(i j:Fin n)(hij:i≠j)(A B:Mat d)(v:Space n d):
    locMat i A (locMat j B v)=locMat j B (locMat i A v) := by
  apply PiLp.ext
  intro z
  simp_rw [loc_apply,Function.update_of_ne hij,Function.update_of_ne (Ne.symm hij),Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro b hb
  have hu:Function.update (Function.update z i b) j c=
      Function.update (Function.update z j c) i b := by
    funext t
    by_cases hi:t=i
    · subst t;simp [Function.update_of_ne hij]
    · by_cases hj:t=j
      · subst t;simp [Function.update_of_ne (Ne.symm hij)]
      · simp [Function.update_of_ne hi,Function.update_of_ne hj]
  rw [hu]
  ring

structure LocalMatrices (n d k:ℕ) where
  mat:Fin n → Bool → Fin k → Mat d
  sym:∀ i x a s t,mat i x a s t=mat i x a t s
  idem:∀ i x a,mat i x a*mat i x a=mat i x a
  ortho:∀ i x a b,a≠b → mat i x a*mat i x b=0
  complete:∀ i x,∑ a:Fin k,mat i x a=1

def LocalMatrices.model {n d k:ℕ}(A:LocalMatrices n d k)(v:Space n d)(hv:‖v‖=1):
    PVMModel (Space n d) n k where
  psi := v
  unit := hv
  P i x a := locMat i (A.mat i x a)
  sym i x a u w := loc_sym i _ (A.sym i x a) u w
  idem i x a w := by rw [loc_mul,A.idem]
  ortho i x a b h w := by rw [loc_mul,A.ortho i x a b h,loc_zero]
  complete i x w := by rw [loc_sum,A.complete,loc_one]
  commute i j h x y a b w := loc_commute i j h _ _ w

def ldot {d:ℕ}(u v:LVec d):ℝ := ∑ a:Fin d,u a*v a
def tensor {n d:ℕ}(f:Fin n → LVec d):Space n d := 
  WithLp.toLp 2 (fun z => ∏ i:Fin n,f i (z i))
def tensorConst {n d:ℕ}(u:LVec d):Space n d := tensor (fun _ => u)

lemma tensor_inner {n d:ℕ}(f g:Fin n → LVec d):
    ⟪tensor f,tensor g⟫_ℝ=∏ i:Fin n,ldot (f i) (g i) := by
  rw [space_inner]
  change (∑ z:Word n d,(∏ i,f i (z i))*(∏ i,g i (z i)))=_
  simp_rw [←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => f i a*g i a)).symm

lemma tensorConst_inner {n d:ℕ}(u v:LVec d):
    ⟪tensorConst (n := n) u,tensorConst v⟫_ℝ=(ldot u v)^n := by
  unfold tensorConst
  rw [tensor_inner]
  simp

lemma tensorConst_scale {n d:ℕ}(c:ℝ)(u:LVec d):
    tensorConst (n := n) (fun a => c*u a)=c^n•tensorConst u := by
  apply PiLp.ext
  intro z
  change (∏ i:Fin n,c*u (z i))=c^n*(∏ i:Fin n,u (z i))
  simp [Finset.prod_mul_distrib]

lemma loc_tensor {n d:ℕ}(A:Mat d)(i:Fin n)(f:Fin n → LVec d):
    locMat i A (tensor f)=tensor (Function.update f i (A.mulVec (f i))) := by
  apply PiLp.ext
  intro z
  rw [loc_apply]
  let R := Finset.univ.erase i
  let t := ∏ j∈R,f j (z j)
  have h(b:Fin d):(∏ j:Fin n,f j (Function.update z i b j))=t*f i b := by
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    unfold t R
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change (∑ b:Fin d,A (z i) b*(∏ j:Fin n,f j (Function.update z i b j)))=
    ∏ j:Fin n,(Function.update f i (A.mulVec (f i))) j (z j)
  simp_rw [h]
  have hright:(∏ j:Fin n,(Function.update f i (A.mulVec (f i))) j (z j))=
    t*(A.mulVec (f i)) (z i) := by
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    unfold t R
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hright]
  unfold Matrix.mulVec dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

lemma applyList_tensor {n d:ℕ}(A:Fin n → Mat d)(s:List (Fin n))(hs:s.Nodup)(f:Fin n → LVec d):
    applyList (fun i => locMat i (A i)) s (tensor f)=
      tensor (fun i => if i∈s then (A i).mulVec (f i) else f i) := by
  induction s with
  | nil => simp [applyList]
  | cons i s ih => 
    obtain ⟨hi,hs'⟩ := List.nodup_cons.mp hs
    rw [applyList,ih hs',loc_tensor]
    congr 1
    funext j
    by_cases hj:j=i
    · subst j;simp [hi]
    · simp [Function.update_of_ne hj,hj]

lemma event_tensor {n d k:ℕ}(A:LocalMatrices n d k)(v:Space n d)(hv:‖v‖=1)
    (x:Input n)(z:Word n k)(f:Fin n → LVec d):
    (A.model v hv).event x z (tensor f)=
      tensor (fun i => (A.mat i (x i) (z i)).mulVec (f i)) := by
  unfold PVMModel.event PVMModel.ops
  change applyList (fun i => locMat i (A.mat i (x i) (z i))) (parties n) (tensor f)=_
  rw [applyList_tensor _ _ (parties_nodup n)]
  congr 1
  funext i
  simp [parties_mem]

#print axioms LocalMatrices.model
#print axioms tensor_inner
#print axioms event_tensor
end UnanimousNS
