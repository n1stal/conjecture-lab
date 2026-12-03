import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open scoped BigOperators
noncomputable section
namespace FranklWeighted

variable {α : Type*} [Fintype α]
def mass (w : α → ℝ) {m : ℕ} (a : Fin m → α) := ∏ j, w (a j)
def total (f : α → ℝ) {m : ℕ} (a : Fin m → α) := ∑ j, f (a j)
def EV (w : α → ℝ) {m : ℕ} (h : (Fin m → α) → ℝ) := ∑ a, mass w a * h a

theorem expect_const_one (w : α → ℝ) (hw : ∑ x, w x = 1) (m : ℕ) :
    EV w (fun _ : Fin m → α => 1) = 1 := by
  classical
  simp only [EV,mul_one,mass,← Fintype.prod_sum, hw,Finset.prod_const_one]

theorem product_factor (w f : α → ℝ) {m : ℕ} (h : (Fin m → α) → ℝ) :
    EV w (fun a : Fin (m+1) → α => f (a 0) * h (fun j => a j.succ)) =
    (∑ x, w x * f x) * EV w h := by
  classical
  unfold EV
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => α)).sum_comp,
      Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [mass,Fin.prod_univ_succ, Fin.consEquiv, mul_left_comm, mul_assoc, mul_comm]

theorem centred_moments (w f : α → ℝ) (hn : ∑ x, w x = 1)
    (hz : ∑ x, w x * f x = 0) (m : ℕ) :
    EV w (total f : (Fin m → α) → ℝ) = 0 ∧
    EV w (fun a : Fin m → α => (total f a)^2) = m * ∑ x, w x * (f x)^2 := by
  classical
  induction m with
  | zero => simp [EV,total]
  | succ m ih =>
    have hsplit (a : Fin (m+1) → α) :
        total f a = f (a 0) + total f (fun j => a j.succ) := Fin.sum_univ_succ _
    have hf := product_factor w f (fun _ : Fin m → α => 1)
    have hg := product_factor w (fun _ => 1) (total f : (Fin m → α) → ℝ)
    have h2 := product_factor w (fun x => (f x)^2) (fun _ : Fin m → α => 1)
    have hcross := product_factor w f (total f : (Fin m → α) → ℝ)
    have htail := product_factor w (fun _ => 1) (fun a : Fin m → α => (total f a)^2)
    simp only [mul_one,one_mul,hz,zero_mul,hn,ih.1,ih.2,expect_const_one w hn] at hf hg h2 hcross htail
    constructor
    · calc
        EV w (total f : (Fin (m+1)→α) → ℝ) =
          EV w (fun a : Fin (m+1)→α => f (a 0)) +
          EV w (fun a : Fin (m+1)→α => total f (fun j=>a j.succ)) := by
            simp only [EV, hsplit, mul_add, Finset.sum_add_distrib]
        _ = _ := by rw [hf,hg]; ring
    · calc
        EV w (fun a : Fin (m+1) → α => (total f a)^2) =
          EV w (fun a : Fin (m+1)→α => (f (a 0))^2) +
          2 * EV w (fun a : Fin (m+1)→α => f (a 0)*total f (fun j=>a j.succ)) +
          EV w (fun a : Fin (m+1)→α => (total f (fun j=>a j.succ))^2) := by
            simp only [EV, hsplit, add_sq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; congr 1
            apply Finset.sum_congr rfl
            intro a _; ring
        _ = _ := by rw [h2,hcross,htail]; push_cast; ring

#print axioms centred_moments
end FranklWeighted
