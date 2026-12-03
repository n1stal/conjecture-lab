module
public import SettingCore
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Module
@[expose] public section
namespace SettingSharp
open scoped BigOperators Pointwise
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {I J A B : Type}
abbrev Beh (I J A B : Type) := I → J → A → B → ℝ

def det (a : I → A) (b : J → B) : Beh I J A B := by
  classical exact fun x y u v => if u = a x ∧ v = b y then 1 else 0

/-- Standard finite hidden-variable local behavior, with exact deterministic
responses. An arbitrary finite index type avoids artificial multiplicities. -/
def Local (p : Beh I J A B) : Prop :=
  ∃ (D : Type) (fin : Fintype D),
    letI := fin
    ∃ (w : D → ℝ) (a : D → I → A) (b : D → J → B),
      (∀ d, 0 ≤ w d) ∧ (∑ d, w d) = 1 ∧ p = ∑ d, w d • det (a d) (b d)

/-- Delete precisely one Bob setting; this is a linear map of the raw joint
probability tables, not only a marginal or equality-score projection. -/
abbrev Delete (y : J) := {z : J // z ≠ y}

def restrict (y : J) : Beh I J A B →ₗ[ℝ] Beh I (Delete y) A B where
  toFun p := fun x z a b => p x z.val a b
  map_add' p q := rfl
  map_smul' t p := rfl

@[simp] theorem restrict_det (y : J) (a : I → A) (b : J → B) :
    restrict y (det a b) = det a (fun z : Delete y => b z.val) := by
  classical rfl

theorem restrict_patch_ignored (y : J) (a : I → A) (b : J → B) (v : B) :
    restrict y (det a (patch b y v)) = restrict y (det a b) := by
  rw [restrict_det,restrict_det]
  congr 1
  funext z
  exact patch_ne _ _ z.property

theorem Local.restrict (p : Beh I J A B) (h : Local p) (y : J) :
    Local (restrict y p) := by
  obtain ⟨D,fin,w,a,b,hw,hs,rfl⟩ := h
  letI := fin
  refine ⟨D,fin,w,a,fun d z => b d z.val,hw,hs,?_⟩
  simp only [map_sum,map_smul,restrict_det]

theorem sectionLocal (p : Beh I J A B) (S : Set J)
    (y : J) (hy : y ∉ S) (h : Local (restrict y p)) :
    Local (fun x (z : S) a b => p x z.val a b) := by
  obtain ⟨D,fin,w,a,b,hw,hs,hp⟩ := h
  letI := fin
  refine ⟨D,fin,w,a,fun d z => b d ⟨z.val,fun e => hy (e ▸ z.property)⟩,hw,hs,?_⟩
  funext x z u v
  have hz : z.val ≠ y := fun e => hy (e ▸ z.property)
  have eq := congrFun (congrFun (congrFun (congrFun hp x) (⟨z.val,hz⟩ : Delete y)) u) v
  simpa [restrict,det,Finset.sum_apply] using eq

variable [Fintype I] [Fintype J] [Fintype A] [Fintype B]

def mass (x : I) (y : J) : Beh I J A B →ₗ[ℝ] ℝ where
  toFun p := ∑ a,∑ b, p x y a b
  map_add' p q := by simp [Finset.sum_add_distrib]
  map_smul' t p := by simp [Finset.mul_sum]

@[simp] theorem mass_det (x : I) (y : J) (a : I → A) (b : J → B) :
    mass x y (det a b) = 1 := by
  classical
  change (∑ u,∑ v, if u = a x ∧ v = b y then (1:ℝ) else 0)=1
  have h (u:A) :(∑ v:B, if u=a x ∧ v=b y then (1:ℝ) else 0)=
      if u=a x then 1 else 0 := by
    by_cases e:u=a x <;>simp[e]
  simp_rw [h]
  simp

def cellUnit (x : I) (y : J) (a : A) (b : B) : Beh I J A B := by
  classical exact fun i j u v => if i=x ∧ j=y ∧ u=a ∧ v=b then 1 else 0

theorem det_expand (a : I → A) (b : J → B) :
    det a b = ∑ x,∑ y,cellUnit x y (a x) (b y) := by
  classical funext i j u v
  simp only [Finset.sum_apply]
  symm
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · unfold cellUnit det
      by_cases z:u=a i∧v=b j
      · have h:i=i∧j=j∧u=a i∧v=b j:=⟨rfl,rfl,z⟩
        rw[ite_eq_left h,ite_eq_left z]
      · have h:¬(i=i∧j=j∧u=a i∧v=b j):=fun h=>z h.2.2
        rw[ite_eq_right h,ite_eq_right z]
    · intro y _ ne; simp [cellUnit,ne.symm]
    · simp
  · intro x _ ne
    apply Finset.sum_eq_zero
    intro y _; simp [cellUnit,ne.symm]
  · simp

-- The following models initially use a binary reported Bob outcome.
def foldScore (F : BellForm I J A) (x0 : I) (y0 : J)
    (x : I) (y : J) (a : A) (b : Bool) : ℝ := by
  classical exact bit b*(F.ell y).u x a +
    (if y=y0 then F.h.u x a else 0) +
    (if x=x0 then bit b*(F.ell y).c else 0) +
    if x=x0 ∧ y=y0 then F.h.c else 0

def rawScore (F : BellForm I J A) (x0 : I) (y0 : J) :
    Beh I J A Bool →ₗ[ℝ]ℝ where
  toFun p := ∑ x,∑ y,∑ a,∑ b, p x y a b * foldScore F x0 y0 x y a b
  map_add' p q := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' t p := by
    change (∑ x:I,∑ y:J,∑ a:A,∑ b:Bool,(t*p x y a b)*foldScore F x0 y0 x y a b)=
      t*(∑ x:I,∑ y:J,∑ a:A,∑ b:Bool,p x y a b*foldScore F x0 y0 x y a b)
    simp_rw [Finset.mul_sum,mul_assoc]

theorem rawScore_det (F : BellForm I J A) (x0 : I) (y0 : J)
    (a : I → A) (b : J → Bool) :
    rawScore F x0 y0 (det a b) = F.detScore (a,b) := by
  classical
  change (∑ x:I,∑ y:J,∑ u:A,∑ v:Bool,det a b x y u v *
    foldScore F x0 y0 x y u v)=_
  have h (x:I) (y:J) : (∑ u:A,∑ v:Bool,det a b x y u v *
    foldScore F x0 y0 x y u v)=foldScore F x0 y0 x y (a x) (b y) := by
    have S (u:A) : (∑ v:Bool,det a b x y u v *
      foldScore F x0 y0 x y u v)=
      if u=a x then foldScore F x0 y0 x y u (b y) else 0 := by
      by_cases e:u=a x <;>cases h:b y <;>simp[det,e,h,ite_mul]
    simp_rw [S]
    simp
  simp_rw [h,foldScore,Finset.sum_add_distrib]
  have c : (∑ x:I,∑ y:J,if x=x0 ∧ y=y0 then F.h.c else 0)=F.h.c := by
    have d (x:I) : (∑ y:J,if x=x0∧y=y0 then F.h.c else 0)=if x=x0 then F.h.c else 0:=by
      by_cases e:x=x0 <;>simp[e]
    simp_rw [d]
    simp
  have t : (∑ x:I,∑ y:J,if x=x0 then bit (b y)*(F.ell y).c else 0)=
      ∑ y:J, bit (b y)*(F.ell y).c := by rw [Finset.sum_comm];simp
  have j : (∑ x:I,∑ y:J,bit (b y)*(F.ell y).u x (a x))=
      ∑ y:J,bit (b y)*(∑ x:I,(F.ell y).u x (a x)):=by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  rw [c,t,j]
  simp [BellForm.detScore,AddForm.eval,mul_add,Finset.sum_add_distrib]
  ring

theorem rawScore_local (F : BellForm I J A) (N : NormalLaws F)
    (x0 : I) (y0 : J) (p : Beh I J A Bool) (h : Local p) :
    0 ≤ rawScore F x0 y0 p := by
  obtain ⟨D,fin,w,a,b,hw,hs,rfl⟩:=h
  letI := fin
  simp only [map_sum,map_smul,smul_eq_mul,rawScore_det]
  exact Finset.sum_nonneg fun d _ =>mul_nonneg (hw d) (valid F N (a d,b d))

def dualForm (L : Beh I J A Bool →ₗ[ℝ]ℝ) : BellForm I J A where
  h := ⟨0,fun x a =>∑ y,L (cellUnit x y a false)⟩
  ell y := ⟨0,fun x a=>L (cellUnit x y a true)-L (cellUnit x y a false)⟩

/-- Every linear functional on raw joint tables pulls back to the additive
binary Bob-word score form, with no independence assumptions. -/
theorem dual_det (L : Beh I J A Bool →ₗ[ℝ]ℝ) (a : I → A) (b : J → Bool):
    L (det a b) = (dualForm L).detScore (a,b) := by
  rw [det_expand]
  simp only [map_sum,BellForm.detScore,AddForm.eval,dualForm,zero_add]
  rw [Finset.sum_comm]
  have e : (∑ x:I,∑ y:J,L (cellUnit x y (a x) false))=∑ y:J,∑ x:I,L (cellUnit x y (a x) false) := Finset.sum_comm
  rw [e,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  cases h:b y <;>simp [h,Finset.sum_sub_distrib]
end
end SettingSharp
