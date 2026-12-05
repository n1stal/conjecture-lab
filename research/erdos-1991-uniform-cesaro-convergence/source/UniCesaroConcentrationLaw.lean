module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset
open scoped BigOperators Classical
set_option maxHeartbeats 400000

/-- Finite expectation and its actual dependent independent product law. -/
def lawExpect {α : Type*} [Fintype α] (w f : α → ℝ) : ℝ :=
  ∑ a, w a * f a

def productLaw {I : Type*} [Fintype I] {Ω : I → Type*}
    (w : ∀ i, Ω i → ℝ) (ω : ∀ i, Ω i) : ℝ :=
  ∏ i, w i (ω i)

theorem productLaw_nonneg {I : Type*} [Fintype I] {Ω : I → Type*}
    (w : ∀ i, Ω i → ℝ) (hw : ∀ i a, 0 ≤ w i a) (ω : ∀ i, Ω i) :
    0 ≤ productLaw w ω := Finset.prod_nonneg (fun i _ => hw i (ω i))

theorem productLaw_total {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (hs : ∀ i, ∑ a, w i a = 1) :
    ∑ ω, productLaw w ω = 1 := by
  classical
  unfold productLaw
  rw [← Fintype.prod_sum]
  simp only [hs,Finset.prod_const_one]

theorem lawExpect_product {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (w X : ∀ i, Ω i → ℝ) :
    lawExpect (productLaw w) (fun ω => ∏ i, X i (ω i)) =
      ∏ i, lawExpect (w i) (X i) := by
  classical
  unfold lawExpect productLaw
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.prod_mul_distrib]

theorem lawExpect_mono {α : Type*} [Fintype α] (w f g : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (h : ∀ a, 0 < w a → f a ≤ g a) :
    lawExpect w f ≤ lawExpect w g := by
  unfold lawExpect
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : 0 < w a
  · exact mul_le_mul_of_nonneg_left (h a ha) (hw a)
  · have he : w a = 0 := le_antisymm (le_of_not_gt ha) (hw a)
    simp [he]

theorem lawExpect_const {α : Type*} [Fintype α] (w : α → ℝ)
    (hs : ∑ a,w a = 1) (c : ℝ) : lawExpect w (fun _ => c) = c := by
  unfold lawExpect
  rw [← Finset.sum_mul, hs,one_mul]

theorem lawExpect_abs_le {α : Type*} [Fintype α] (w f : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a,w a = 1) {B : ℝ}
    (h : ∀ a, 0 < w a → |f a| ≤ B) : |lawExpect w f| ≤ B := by
  calc
    _ ≤ ∑ a, |w a * f a| := Finset.abs_sum_le_sum_abs _ _
    _ = lawExpect w (fun a=>|f a|) := by
      unfold lawExpect
      apply Finset.sum_congr rfl
      intro a _
      rw [abs_mul,abs_of_nonneg (hw a)]
    _ ≤ lawExpect w (fun _=>B) := lawExpect_mono _ _ _ hw h
    _ = B := lawExpect_const _ hs _

theorem lawExpect_center {α : Type*} [Fintype α] (w f : α → ℝ)
    (hs : ∑ a,w a = 1) :
    lawExpect w (fun a=>f a-lawExpect w f) = 0 := by
  unfold lawExpect
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul,sub_self]

def eventMass {α : Type*} [Fintype α] (w : α → ℝ) (p : α→Prop) : ℝ :=
  lawExpect w (fun a => if p a then 1 else 0)

theorem eventMass_union {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (p : β → α → Prop) :
    eventMass w (fun a => ∃ b,p b a) ≤ ∑ b,eventMass w (p b) := by
  classical
  unfold eventMass
  calc
    _ ≤ lawExpect w (fun a=> ∑ b, if p b a then 1 else 0) := by
      apply lawExpect_mono _ _ _ hw
      intro a _
      by_cases ha : ∃ b,p b a
      · obtain ⟨b,hb⟩:=ha
        rw [ite_eq_left ⟨b,hb⟩]
        exact (show (1:ℝ) = if p b a then 1 else 0 by simp [hb]).le.trans
          (Finset.single_le_sum (f:=fun y : β => if p y a then (1:ℝ) else 0)
            (fun y _=>by split <;> norm_num) (Finset.mem_univ b))
      · rw [ite_eq_right ha]
        exact Finset.sum_nonneg (fun b _=>by split <;> norm_num)
    _ = _ := by
      unfold lawExpect
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm

theorem exists_good_law {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a,w a = 1)
    (p : α→Prop) (hp : eventMass w p < 1) :
    ∃ a,0 < w a ∧ ¬ p a := by
  classical
  by_contra h
  push Not at h
  have he : eventMass w p = 1 := by
    unfold eventMass
    calc
      lawExpect w (fun a=>if p a then 1 else 0) = lawExpect w (fun _=>1) := by
        unfold lawExpect
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : 0 < w a
        · simp [h a ha]
        · have hz : w a = 0 := le_antisymm (le_of_not_gt ha) (hw a)
          simp [hz]
      _ = 1 := lawExpect_const _ hs _
  linarith

theorem eventMass_power_tail {α : Type*} [Fintype α]
    (w F : α → ℝ) (hw : ∀ a,0 ≤ w a) (p : ℕ) {t : ℝ} (ht : 0<t) :
    eventMass w (fun a => t < |F a|) ≤
      lawExpect w (fun a=>|F a| ^p) / t^p := by
  classical
  have htp : 0<t^p := pow_pos ht _
  apply (le_div_iff₀ htp).2
  unfold eventMass lawExpect
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw a)
  change (if t < |F a| then (1:ℝ) else 0)*t^p ≤ |F a|^p
  by_cases h : t < |F a|
  · rw [ite_eq_left h,one_mul]
    exact pow_le_pow_left₀ ht.le h.le _
  · rw [ite_eq_right h,zero_mul]
    positivity

end Erdos1991Cesaro.Uniform
