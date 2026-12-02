module
public import FibreTracking
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
@[expose] public section
set_option linter.unusedSimpArgs false
open Finset Set
namespace EhrhartCluster
variable {I E:Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
def simplexWeights(I:Type*)[Fintype I]:Set (I→ℝ):={w|(∀i,0≤w i) ∧ ∑i,w i=1}
theorem layered_hull (C:I→Set E)(hc:∀i,Convex ℝ (C i))(non:∀i,(C i).Nonempty):
    convexHull ℝ (⋃i,C i)=weightedSection (simplexWeights I) C:=by
  classical
  refine le_antisymm (convexHull_min ?_ ?_) ?_
  · rintro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    choose p hp using non
    refine ⟨Pi.single i 1,⟨fun j=>?_,?_⟩,Function.update p i x,?_,?_⟩
    · by_cases h:j=i <;> simp [h,Pi.single_apply]
    · simp [Pi.single_apply]
    · intro j;by_cases h:j=i
      · subst j;simpa using hi
      · simpa [Function.update_of_ne h] using hp j
    · simp [Pi.single_apply,ite_smul]
  · intro x hx y hy a b ha hb hab
    obtain ⟨s,hs,p,hp,rfl⟩:=hx
    obtain ⟨t,ht,q,hq,rfl⟩:=hy
    let w:I→ℝ:=fun i=>a*s i+b*t i
    have wn(i:I):0≤w i:=add_nonneg (mul_nonneg ha (hs.1 i)) (mul_nonneg hb (ht.1 i))
    have wz(i:I)(h:w i=0):a*s i=0 ∧ b*t i=0:=by
      have A:=mul_nonneg ha (hs.1 i);have B:=mul_nonneg hb (ht.1 i)
      dsimp [w] at h;constructor <;> linarith
    let u:I→E:=fun i=>if w i=0 then p i else (a*s i/w i) • p i+(b*t i/w i) • q i
    have E1 (i:I)(h:w i≠0): a*s i/w i+b*t i/w i=1:=by rw [←add_div];exact div_self h
    refine ⟨w,⟨wn,?_⟩,u,?_,?_⟩
    · dsimp [w];rw [sum_add_distrib,←mul_sum,←mul_sum,hs.2,ht.2];simpa using hab
    · intro i;by_cases h:w i=0
      · simpa [u,h] using hp i
      · simp only [u,ite_eq_right h]
        exact hc i (hp i) (hq i) (div_nonneg (mul_nonneg ha (hs.1 i)) (wn i))
          (div_nonneg (mul_nonneg hb (ht.1 i)) (wn i)) (E1 i h)
    · rw [smul_sum,smul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _
      simp only [smul_smul]
      by_cases h:w i=0
      · simp [(wz i h).1,(wz i h).2,h]
      · simp only [u,ite_eq_right h,smul_add,smul_smul]
        congr 1 <;> congr 1 <;> field_simp
  · rintro x ⟨w,hw,p,hp,rfl⟩
    have H:=Finset.univ.centerMass_mem_convexHull (w:=w) (fun i _=>hw.1 i) (by linarith [hw.2] : 0<∑i∈Finset.univ,w i)
      (fun i (_:i∈Finset.univ)=>mem_iUnion.mpr ⟨i,hp i⟩)
    simpa [Finset.centerMass,hw.2] using H
#print axioms layered_hull
end EhrhartCluster
