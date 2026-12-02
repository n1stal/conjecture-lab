module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Lattice.Nat
@[expose] public section
namespace RobustSumset
open Finset

def sumset (A B:Finset ℤ) : Finset ℤ := (A.product B).image (fun p=>p.1+p.2)

def robustCandidates (A B : Finset ℤ) : Set ℕ :=
  {s | ∃ X⊆A, ∃ Y⊆B, A.card≤2*X.card ∧ B.card≤2*Y.card ∧ s=(sumset X Y).card}

noncomputable def robustMinimum (A B : Finset ℤ) : ℕ := sInf (robustCandidates A B)

def Question7 : Prop :=
  ∃ c:ℝ, 0<c ∧ ∀ A B:Finset ℤ, A.card=B.card → 0<A.card →
    ∃ B'⊆B, (B'.card:ℝ)≤c*(robustMinimum A B:ℝ)/(A.card:ℝ) ∧
      robustMinimum A B≤(sumset A B').card

theorem blt_question7_false : ¬ Question7 := by
  sorry

theorem blt_question7_quantitative (k:ℕ) :
    ∃ A:Finset ℤ, A.card=2^(12*k) ∧
      (3:ℝ)^(12*k)/6≤(robustMinimum A A:ℝ) ∧
      ∀ C⊆A, robustMinimum A A≤(sumset A C).card →
        ((7/6:ℝ)^k-6)*(robustMinimum A A:ℝ)≤(C.card:ℝ)*A.card := by
  sorry
end RobustSumset
