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

open Finset

def tag (r i : ℕ) : ℕ := if i < r then i+1 else 0

def absN (a b : ℕ) : ℕ := (a-b)+(b-a)

def distN (r i j : ℕ) : ℕ :=
  absN (i-r) (j-r) + if tag r i=tag r j then 0 else 1

noncomputable def totalDist (n r i:ℕ) : ℝ := ∑ j ∈ range n, (distN r i j:ℝ)

def distanceTotals (n k:ℕ) : Set ℝ := {v | ∃ i < n, v=totalDist n (k-1) i}

noncomputable def proximity (n k:ℕ) : ℝ := sInf (distanceTotals n k)/((n:ℝ)-1)
noncomputable def remoteness (n k:ℕ) : ℝ := sSup (distanceTotals n k)/((n:ℝ)-1)

theorem conjecture22_product_counterexamples (N:ℕ) (hN:100 ≤ N) :
    qIndex (10*N) ((10*N)/2)*proximity (10*N) ((10*N)/2) <
      qIndex (10*N) (4*N)*proximity (10*N) (4*N) := by sorry

theorem conjecture23_product_counterexamples (N:ℕ) (hN:100 ≤ N) :
    (qIndex (10*N) ((10*N)/2+2)*remoteness (10*N) ((10*N)/2+2) <
      qIndex (10*N) (6*N)*remoteness (10*N) (6*N)) ∧
    (qIndex (10*N) ((10*N)/2+3)*remoteness (10*N) ((10*N)/2+3) <
      qIndex (10*N) (6*N)*remoteness (10*N) (6*N)) := by sorry

abbrev GridV (m:ℕ) := Fin m × Fin m

def gridAdj {m:ℕ} (v w:GridV m) : Prop :=
  (v.1=w.1 ∧ v.2≠w.2) ∨ (v.1≠w.1 ∧ v.2=w.2)

instance {m} (v w:GridV m) : Decidable (gridAdj v w) :=
  inferInstanceAs (Decidable ((v.1=w.1 ∧ v.2≠w.2) ∨ (v.1≠w.1 ∧ v.2=w.2)))

def gridDist {m:ℕ} (v w:GridV m) : ℕ :=
  (if v.1=w.1 then 0 else 1)+(if v.2=w.2 then 0 else 1)

noncomputable def gridNorm {m:ℕ} (x:GridV m→ℝ) : ℝ := ∑ v,x v^2

noncomputable def gridEnergy {m:ℕ} (x:GridV m→ℝ) : ℝ :=
  (∑ v,∑ w,if gridAdj v w then (x v+x w)^2 else 0)/2

def gridQRatios (m:ℕ) : Set ℝ :=
  {r | ∃ x:GridV m→ℝ,0 < gridNorm x ∧ r=gridEnergy x/gridNorm x}

noncomputable def gridQIndex (m:ℕ) : ℝ := sSup (gridQRatios m)

noncomputable def gridTotal {m:ℕ} (v:GridV m) : ℝ :=
  ∑ w,(gridDist v w:ℝ)

def gridTotals (m:ℕ) : Set ℝ := {r | ∃ v:GridV m,r=gridTotal v}

noncomputable def gridRemoteness (m:ℕ) : ℝ := sSup (gridTotals m)/((m:ℝ)^2-1)

theorem conjecture23_sum_counterexamples (N:ℕ) (hN:9 ≤ N) :
    let n := Fintype.card (GridV (2*N))
    4 ≤ n ∧ Even n ∧
      gridQIndex (2*N)+gridRemoteness (2*N)<
        4+((n:ℝ)^2)/(4*((n:ℝ)-1)) := by sorry
end HL
