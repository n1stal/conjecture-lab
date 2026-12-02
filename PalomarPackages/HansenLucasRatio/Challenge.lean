module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

namespace HL
open scoped BigOperators

def kiteEdge {n : ℕ} (k : ℕ) (i j : Fin n) : Prop :=
  i.val < j.val ∧ (j.val < k ∨ (k ≤ j.val ∧ i.val + 1 = j.val))

instance {n} (k : ℕ) (i j : Fin n) : Decidable (kiteEdge k i j) :=
  inferInstanceAs (Decidable (i.val < j.val ∧ (j.val < k ∨ (k ≤ j.val ∧ i.val + 1 = j.val))))

noncomputable def normSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

noncomputable def Qform {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if kiteEdge k i j then (x i + x j)^2 else 0

noncomputable def Lform {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if kiteEdge k i j then (x i - x j)^2 else 0

noncomputable def QRatios (n k : ℕ) : Set ℝ :=
  {r | ∃ x : Fin n → ℝ, 0 < normSq x ∧ r = Qform k x / normSq x}

noncomputable def LRatios (n k : ℕ) : Set ℝ :=
  {r | ∃ x : Fin n → ℝ, 0 < normSq x ∧ (∑ i, x i) = 0 ∧ r = Lform k x / normSq x}

noncomputable def qIndex (n k : ℕ) : ℝ := sSup (QRatios n k)
noncomputable def algebraicConnectivity (n k : ℕ) : ℝ := sInf (LRatios n k)

theorem conjecture25_ratio_counterexample :
    ∃ n k : ℕ, 6 ≤ n ∧ 2 ≤ k ∧ k < n ∧
      0 < algebraicConnectivity n (n/3+1) ∧ 0 < algebraicConnectivity n k ∧
      qIndex n (n/3+1) / algebraicConnectivity n (n/3+1) <
        qIndex n k / algebraicConnectivity n k := by sorry

theorem infinite_ratio_counterexamples (N:ℕ) (hN:100 ≤ N) :
    0 < algebraicConnectivity (6*N) ((6*N)/3+1) ∧
    0 < algebraicConnectivity (6*N) (3*N) ∧
    qIndex (6*N) ((6*N)/3+1) / algebraicConnectivity (6*N) ((6*N)/3+1) <
      qIndex (6*N) (3*N) / algebraicConnectivity (6*N) (3*N) := by sorry
end HL
