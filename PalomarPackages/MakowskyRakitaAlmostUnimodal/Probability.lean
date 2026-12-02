module
public import Model
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace RandomIndependent
open Finset
open scoped BigOperators
noncomputable section
variable {Ω : Type*} [Fintype Ω]

def avg (f : Ω→ℝ) : ℝ := (∑ x,f x)/Fintype.card Ω

def indicator (P : Prop) : ℝ := by classical exact if P then 1 else 0

theorem avg_mono (f g : Ω→ℝ) (h : ∀x,f x  ≤  g x) : avg f ≤ avg g := by
  unfold avg; exact div_le_div_of_nonneg_right (sum_le_sum fun x _=>h x) (by positivity)

theorem avg_add (f g : Ω→ℝ) : avg (fun x=>f x+g x)=avg f+avg g := by
  simp [avg,sum_add_distrib,add_div]

theorem avg_sub (f g : Ω→ℝ) : avg (fun x=>f x-g x)=avg f-avg g := by
  simp [avg,sum_sub_distrib,sub_div]

theorem avg_mul (c : ℝ) (f : Ω→ℝ) : avg (fun x=>c*f x)=c*avg f := by
  simp [avg,←mul_sum,mul_div_assoc]

theorem avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω=>c)=c := by
  unfold avg
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have h : (Fintype.card Ω:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem avg_sum {ι : Type*} [Fintype ι] (f : ι→Ω→ℝ) :
    avg (fun x=>∑i,f i x)=∑ i,avg (f i) := by
  unfold avg; simp only [div_eq_mul_inv]; rw [sum_comm,sum_mul]

theorem avg_indicator (P : Ω→Prop) : avg (fun x=>indicator (P x))=prob Ω P := by
  classical
  unfold avg indicator prob
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [sum_ite]
  simp

theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  classical
  unfold indicator; split <;>  norm_num

theorem indicator_mul (P Q : Prop) : indicator P*indicator Q=indicator (P∧Q) := by
  classical
  by_cases hP:P <;>  by_cases hQ:Q <;>  simp [indicator,hP,hQ]

theorem prob_nonneg (P : Ω→Prop) : 0 ≤ prob Ω P := by unfold prob; positivity

theorem prob_mono (P Q : Ω→Prop) (h:∀x,P x→Q x) : prob Ω P ≤ prob Ω Q := by
  rw [←avg_indicator,←avg_indicator]
  apply avg_mono
  intro x
  classical
  by_cases hp:P x
  · simp [indicator,hp,h x hp]
  · rw [show indicator (P x)=0 by simp [indicator,hp]]
    exact indicator_nonneg _

theorem prob_union {ι : Type*} [Fintype ι] (P : ι→Ω→Prop) :
    prob Ω (fun x=>∃i,P i x) ≤ ∑i,prob Ω (P i) := by
  simp_rw [←avg_indicator]
  rw [←avg_sum]
  apply avg_mono
  intro x
  classical
  by_cases h:∃i,P i x
  · obtain ⟨i,hi⟩ := h
    rw [show indicator (∃i,P i x)=1 by simp [indicator,show ∃ j,P j x from ⟨i,hi⟩],←show indicator (P i x)=1 by simp [indicator,hi]]
    exact single_le_sum (f:=fun j=>indicator (P j x)) (fun j _=>indicator_nonneg _) (mem_univ i)
  · rw [show indicator (∃i,P i x)=0 by simp [indicator,h]]
    exact sum_nonneg (fun _ _=>indicator_nonneg _)

theorem prob_union_two (P Q : Ω→Prop) : prob Ω (fun x=>P x∨Q x) ≤ prob Ω P+prob Ω Q := by
  simp_rw [←avg_indicator]
  rw [←avg_add]
  apply avg_mono
  intro x
  classical
  by_cases hp:P x <;>  by_cases hq:Q x <;>  simp [indicator,hp,hq]

theorem prob_compl [Nonempty Ω] (P:Ω→Prop) : prob Ω P+prob Ω (fun x=>¬P x)=1 := by
  simp_rw [←avg_indicator]
  rw [←avg_add,←avg_const (Ω:=Ω) 1]
  congr 1; funext x
  classical
  by_cases h:P x <;>  simp [indicator,h]

theorem cheb_relative (f : Ω→ℝ) (μ : ℝ) (hμ:0<μ) :
    prob Ω (fun x=> |f x-μ| > μ/10) ≤ 100*(avg (fun x=>(f x-μ)^2)/μ^2) := by
  have hm := avg_mono (fun x => (μ/10)^2*indicator (|f x-μ| > μ/10))
    (fun x=>(f x-μ)^2) ?_
  · rw [avg_mul,avg_indicator] at hm
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (show 0<μ^2 by positivity)).2
    nlinarith
  · intro x
    classical
    by_cases h:|f x-μ| > μ/10
    · simp only [indicator,h,ite_true,mul_one]
      have := mul_pos (show 0< |f x-μ| - μ/10 by linarith)
        (show 0< |f x-μ| + μ/10 by positivity)
      rw [←sq_abs (f x-μ)]
      nlinarith
    · simp [indicator,h,sq_nonneg]

theorem variance_identity [Nonempty Ω] (f : Ω→ℝ) (μ:ℝ) (h:avg f=μ) :
    avg (fun x=>(f x-μ)^2)=avg (fun x=>f x^2)-μ^2 := by
  have hf : (fun x=>(f x-μ)^2)=(fun x=>(f x^2-2*μ*f x)+μ^2) := by
    funext x; ring
  rw [hf,avg_add,avg_sub,avg_mul,h,avg_const]
  ring

end
end RandomIndependent
