module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section
open Matrix BigOperators
namespace OrderedPhylo

def TPM (A : ℕ → ℕ → ℚ) (N : ℕ) : Prop :=
  ∀ (r : ℕ) (I J : Fin r → ℕ), StrictMono I → StrictMono J →
    (∀ i, I i ≤ N) → 0 ≤ Matrix.det (Matrix.of fun i j => A (I i) (J j))

def TP (A : ℕ → ℕ → ℚ) : Prop := ∀ N, TPM A N

def D : ℕ → ℕ → ℚ
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 0
  | n+1,k+1 => ((n+k+2).factorial:ℚ) / ((k+1).factorial:ℚ) * (n.choose k:ℚ)

def Drev (n k : ℕ) : ℚ := if k ≤ n then D n (n-k) else 0

/-- Deb–Sokal Conjecture 4.17(a): the ordered-tree triangle is totally positive. -/
theorem ordered_triangle_tp : TP D := by sorry
/-- Deb–Sokal Conjecture 4.17(b): the row reversal is totally positive. -/
theorem ordered_reversed_tp : TP Drev := by sorry
end OrderedPhylo
