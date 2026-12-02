module
public import ProbUnion
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace JiangPolyanskii
open scoped BigOperators
open Finset
noncomputable section
variable {Ω I:Type*} [Fintype Ω]
variable (S:Finset I) (H:Ω→I→Prop) [∀ x i,Decidable (H x i)]

def cutAvg (f:Ω→ℝ) : ℝ := (∑ x,f x)/(Fintype.card Ω:ℝ)

lemma cutAvg_mono (f g:Ω→ℝ) (h:∀ x,f x≤g x) : cutAvg f≤cutAvg g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun x _=>h x

lemma cutAvg_ite (P:Ω→Prop) [DecidablePred P] : cutAvg (fun x=>if P x then 1 else 0)=uniformProb Ω P := by
  rw [uniformProb_eq_card]
  unfold cutAvg
  congr 1
  rw [←Finset.sum_filter]
  simp [Fintype.card_subtype]

lemma cutAvg_sum {J:Type*} (T:Finset J) (f:J→Ω→ℝ) :
    cutAvg (fun x=>∑ j∈T,f j x)=∑ j∈T,cutAvg (f j) := by
  unfold cutAvg
  simp_rw [div_eq_mul_inv]
  rw [Finset.sum_comm,Finset.sum_mul]

lemma cutAvg_mul (c:ℝ) (f:Ω→ℝ) : cutAvg (fun x=>c*f x)=c*cutAvg f := by
  unfold cutAvg
  rw [←Finset.mul_sum,mul_div_assoc]

omit [Fintype Ω] in
lemma prod_hits (J:Finset I) (x:Ω) :
    (∏ i∈J, (if H x i then (1:ℝ) else 0)) = (if ∀ i∈J,H x i then 1 else 0) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [Finset.prod_insert hi,ih]
    by_cases h1:H x i <;> by_cases h2:∀ j∈J,H x j <;> simp [h1,h2]

omit [Fintype Ω] in
lemma pow_hit_card (x:Ω) :
    (2:ℝ)^(S.filter (H x)).card = ∏ i∈S, (1+(if H x i then (1:ℝ) else 0)) := by
  classical
  rw [←Finset.prod_const]
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi:H x i <;> norm_num [hi]

theorem mgf_le_product (p:I→ℝ)
    (hjoint:∀ J⊆S, uniformProb Ω (fun x=>∀ i∈J,H x i)≤∏ i∈J,p i) :
    cutAvg (fun x=>(2:ℝ)^(S.filter (H x)).card)≤∏ i∈S,(1+p i) := by
  classical
  calc
    _ = cutAvg (fun x=>∑ J∈S.powerset,if ∀i∈J,H x i then (1:ℝ) else 0) := by
      apply congrArg cutAvg
      funext x
      rw [pow_hit_card,Finset.prod_one_add]
      exact Finset.sum_congr rfl fun J _=>prod_hits H J x
    _ = ∑ J∈S.powerset,uniformProb Ω (fun x=>∀i∈J,H x i) := by
      rw [cutAvg_sum]
      exact Finset.sum_congr rfl fun J _=>cutAvg_ite _
    _ ≤ ∑ J∈S.powerset,∏i∈J,p i := by
      apply Finset.sum_le_sum
      intro J hJ
      exact hjoint J (mem_powerset.mp hJ)
    _ = _ := (Finset.prod_one_add S).symm

theorem mgf_tail (p:I→ℝ) (k:ℕ)
    (hjoint:∀ J⊆S, uniformProb Ω (fun x=>∀ i∈J,H x i)≤∏ i∈J,p i) :
    uniformProb Ω (fun x=>k≤(S.filter (H x)).card) ≤
      (∏ i∈S,(1+p i))/(2:ℝ)^k := by
  have hmono := cutAvg_mono
    (fun x:Ω=>(2:ℝ)^k*(if k≤(S.filter (H x)).card then 1 else 0))
    (fun x:Ω=>(2:ℝ)^(S.filter (H x)).card) (by
      intro x
      by_cases h:k≤(S.filter (H x)).card
      · simp only [ite_eq_left h,mul_one]
        exact pow_le_pow_right₀ (by norm_num) h
      · simp only [ite_eq_right h,mul_zero]
        positivity)
  rw [cutAvg_mul,cutAvg_ite] at hmono
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact hmono.trans (mgf_le_product S H p hjoint)

#print axioms mgf_tail
end
end JiangPolyanskii
