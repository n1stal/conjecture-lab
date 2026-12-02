module
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Rat.Cast.Order
@[expose] public section
namespace SuperStandardIncidence
open Finset Matrix Module LinearMap
open scoped BigOperators
noncomputable section

def SourceStandard {n} (B : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, i ∈ B → 2 * (B.filter (fun j => j ≤ i)).card ≤ i.val + 1

def SourceSuperStandard {n} (B : Finset (Fin n)) : Prop :=
  SourceStandard B ∧
  ∀ i : Fin n, i ∈ B → i.val + 1 + 2 * B.card < n + 2 * (B.filter (fun j => j ≤ i)).card

def mu (n k : ℕ) : ℕ := if k=0 then 1 else n.choose k - n.choose (k-1)

abbrev SourceRows (n i : ℕ) := {A : Finset (Fin n) // A.card ≤ i ∧ SourceSuperStandard A}
abbrev SourceCols (n j : ℕ) := {B : Finset (Fin n) // B.card = j ∧ SourceStandard B}

def sourceMatrix (n i j : ℕ) : Matrix (SourceRows n i) (SourceCols n j) ℤ :=
  fun A B => if A.val ⊆ B.val then 1 else 0

def IndexOne {R C : Type*} [fr : Fintype R] (M : Matrix R C ℤ) : Prop :=
  ∀ y : C → ℤ,
    (∃ c : R → ℚ, ∀ B, (∑ A,c A*(M A B:ℚ)) = (y B:ℚ)) →
    ∃ d : R → ℤ, ∀ B, (∑ A,d A*M A B) = y B

theorem ducey_conjecture_E3 (n i j : ℕ) (hi : 3*i ≤ n+1) (hj : 3*j ≤ n+1)
    [fr:Fintype (SourceRows n i)] [fc:Fintype (SourceCols n j)] :
    Nat.card (SourceRows n i) = mu n i ∧
    Nat.card (SourceCols n j) = mu n j ∧
    ((sourceMatrix n i j).map (Int.castRingHom ℚ)).rank =
      min (Nat.card (SourceRows n i)) (Nat.card (SourceCols n j)) ∧
    IndexOne (sourceMatrix n i j) := by sorry

theorem source_square_inverse (n k : ℕ) (hk : 3*k ≤ n+1)
    [fr:Fintype (SourceRows n k)] [fc:Fintype (SourceCols n k)] :
    ∃ N : Matrix (SourceCols n k) (SourceRows n k) ℤ,
      sourceMatrix n k k * N = 1 ∧ N * sourceMatrix n k k = 1 := by sorry

theorem source_rows_excess (n k : ℕ) (hn : 2*k ≤ n) (hsmall : n+1 < 3*k) :
    mu n k < Nat.card (SourceRows n k) := by sorry

theorem source_sharp_threshold (n k : ℕ) (hn : 2*k ≤ n) :
    Nat.card (SourceRows n k) = mu n k ↔ 3*k ≤ n+1 := by sorry

end
end SuperStandardIncidence
