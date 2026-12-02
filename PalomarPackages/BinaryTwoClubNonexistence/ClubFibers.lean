module
public import ClubGraphForm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace BinaryTwoClub
open Module Classical Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]

def fiberSize (f:K→ₗ[ZMod 2] K)(a:K) : ℕ :=
 (Finset.univ.filter (fun x:Kˣ=>slope f x=a)).card

def missingValues (f:K→ₗ[ZMod 2] K) : Finset K := Finset.univ.filter (fun a=>fiberSize f a=0)

theorem fiberSize_eq (f:K→ₗ[ZMod 2]K)(a:K) :
    fiberSize f a=Nat.card (slopeFiber f a) := by
  unfold slopeFiber
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (fun x:Kˣ=>slope f x=a)).symm

theorem sum_fiberSize (f:K→ₗ[ZMod 2]K) : (∑ a:K,fiberSize f a)=Fintype.card K-1 := by
  rw [←Fintype.card_units]
  unfold fiberSize
  exact (Finset.card_eq_sum_card_fiberwise (f:=slope f) (s:=Finset.univ) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)).symm

theorem missing_card_three (f:K→ₗ[ZMod 2]K)(w:K)
    (hw:fiberSize f w=3)(ho:∀a,a≠w→fiberSize f a≤1) :
    (missingValues f).card=3 := by
  have h (a:K) : fiberSize f a+(if a∈missingValues f then 1 else 0) =
      1 + (if a=w then 2 else 0) := by
    by_cases ha:a=w
    · subst a
      simp [missingValues,hw]
    · have hh:=ho a ha
      by_cases hz:fiberSize f a=0
      · simp [missingValues,hz,ha]
      · have hh':fiberSize f a=1:=by omega
        simp [missingValues,hh',ha]
  have hs:=Finset.sum_congr (rfl: (Finset.univ:Finset K)=Finset.univ) (fun a _=>h a)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
  have h1:(∑ a:K,if a∈missingValues f then (1:ℕ) else 0)=(missingValues f).card := by simp
  have h2:(∑ a:K,if a=w then (2:ℕ) else 0)=2 := by simp
  rw [h1,h2,sum_fiberSize] at hs
  have hsum : Fintype.card K-1+(missingValues f).card=Fintype.card K+2 := by simpa [h1] using hs
  have hcard : 0<Fintype.card K := Fintype.card_pos
  omega

theorem char2_add_self (a:K) : a+a=0 := by
 have h : (2:K)=0 := CharP.cast_eq_zero K 2
 rw [←two_mul,h,zero_mul]

theorem char2_neg (a:K) : -a=a :=
  neg_eq_of_add_eq_zero_left (char2_add_self a)

def shiftLinear (f:K→ₗ[ZMod 2]K)(b:K) : K→ₗ[ZMod 2]K :=
  f + b • LinearMap.id

theorem slope_shift (f:K→ₗ[ZMod 2]K)(b:K)(x:Kˣ) :
    slope (shiftLinear f b) x = slope f x+b := by
  unfold slope shiftLinear
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul,add_div,mul_div_cancel_right₀ _ (Units.ne_zero _)]

theorem fiberSize_shift (f:K→ₗ[ZMod 2]K)(b a:K) :
    fiberSize (shiftLinear f b) a = fiberSize f (a+b) := by
  unfold fiberSize
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and,slope_shift]
  constructor
  · intro h
    rw [←h,add_assoc,char2_add_self,add_zero]
  · intro h
    rw [h,add_assoc,char2_add_self,add_zero]

theorem normalized_fibers (n:ℕ)(U:Submodule (ZMod 2) (K×K))
    (hu:IsTwoClub n U)(hc:Fintype.card K=2^n) :
    ∃ (f:K→ₗ[ZMod 2]K) (u v w:K),
      u≠0 ∧ v≠0 ∧ u≠v ∧ w≠u ∧ w≠v ∧ w≠u+v ∧
      ∀a:K,fiberSize f a=(if a=w then 3 else if a=u ∨ a=v ∨ a=u+v then 0 else 1) := by
  obtain ⟨f,w,hw,ho⟩:=slope_fiber_spectrum n U hu hc
  have hw' : fiberSize f w=3 := (fiberSize_eq f w).trans hw
  have ho' (a:K)(ha:a≠w):fiberSize f a≤1 := (fiberSize_eq f a).trans_le (ho a ha)
  obtain ⟨u0,v0,z0,huv,huz,hvz,hm⟩ := Finset.card_eq_three.mp (missing_card_three f w hw' ho')
  have hm' (a:K): fiberSize f a=0 ↔ a=u0 ∨ a=v0 ∨ a=z0 := by
    have h:(a∈missingValues f) ↔ a∈({u0,v0,z0}:Finset K) := by rw [hm]
    simpa [missingValues] using h
  have hwu0:w≠u0:=fun h=>by have := (hm' w).mpr (Or.inl h); omega
  have hwv0:w≠v0:=fun h=>by have := (hm' w).mpr (Or.inr (Or.inl h)); omega
  have hwz0:w≠z0:=fun h=>by have := (hm' w).mpr (Or.inr (Or.inr h)); omega
  let b:=u0+v0+z0
  let u:=u0+b
  let v:=v0+b
  let w':=w+b
  have hz:u+v=z0+b := by
    change (u0+b)+(v0+b)=z0+b
    calc
      _ = u0+v0+(b+b) := by ring
      _ = u0+v0 := by rw [char2_add_self,add_zero]
      _ = z0+b := by unfold b; rw [←add_assoc,add_comm z0 (u0+v0),add_assoc,char2_add_self,add_zero]
  refine ⟨shiftLinear f b,u,v,w',?_,?_,?_,?_,?_,?_,?_⟩
  · intro h
    have he:v0+z0=0 := by
      unfold u b at h
      rw [show u0+(u0+v0+z0)=(u0+u0)+(v0+z0) by ring,char2_add_self,zero_add] at h
      exact h
    exact hvz (by rw [←char2_neg z0]; exact eq_neg_of_add_eq_zero_left he)
  · intro h
    have he:u0+z0=0 := by
      unfold v b at h
      rw [show v0+(u0+v0+z0)=(v0+v0)+(u0+z0) by ring,char2_add_self,zero_add] at h
      exact h
    exact huz (by rw [←char2_neg z0]; exact eq_neg_of_add_eq_zero_left he)
  · intro h; exact huv (add_right_cancel h)
  · intro h; exact hwu0 (add_right_cancel h)
  · intro h; exact hwv0 (add_right_cancel h)
  · rw [hz]; intro h; exact hwz0 (add_right_cancel h)
  · intro a
    have h (x:K) : a+b=x ↔ a=x+b := by
      constructor <;> intro e
      · rw [←e,add_assoc,char2_add_self,add_zero]
      · rw [e,add_assoc,char2_add_self,add_zero]
    have hfw : a+b=w ↔ a=w' := h w
    have hfu : a+b=u0 ↔ a=u := h u0
    have hfv : a+b=v0 ↔ a=v := h v0
    have hfz : a+b=z0 ↔ a=u+v := by rw [hz]; exact h z0
    rw [fiberSize_shift]
    by_cases ha:a=w'
    · rw [ite_eq_left ha,hfw.mpr ha,hw']
    · rw [ite_eq_right ha]
      have hneq:a+b≠w:=fun he=>ha (hfw.mp he)
      have hle:=ho' _ hneq
      by_cases hzero:a=u∨a=v∨a=u+v
      · rw [ite_eq_left hzero]
        apply (hm' (a+b)).mpr
        simpa [hfu,hfv,hfz] using hzero
      · rw [ite_eq_right hzero]
        have hh:fiberSize f (a+b)≠0 := by
          intro he
          apply hzero
          simpa [hfu,hfv,hfz] using (hm' _).mp he
        omega

end
end BinaryTwoClub
