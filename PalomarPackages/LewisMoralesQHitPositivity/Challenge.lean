module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Fintype.Pi
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
@[expose] public section
namespace QHit
open Polynomial Finset Classical
open scoped BigOperators
noncomputable section

def qFact (q n : ℕ) : ℚ :=
  ∏ j ∈ range n, ((q:ℚ)^(j+1)-1)/((q:ℚ)-1)

def pochInv (q r : ℕ) : ℚ[X] :=
  ∏ j ∈ range r, (1-C (((q:ℚ)^j)⁻¹)*X)

def literalHit (q m n : ℕ) (mr : ℕ → ℕ) : ℚ[X] :=
  C ((q:ℚ)^(m*(m-1)/2)) *
    ∑ r ∈ range (m+1), C ((mr r:ℚ)/((q:ℚ)-1)^r *
      qFact q (n-r)/qFact q (n-m)*(-1)^r) * pochInv q r

variable {K:Type*} [hK:Field K] [hF:Fintype K]
variable {m n:ℕ}

def BoardMatrices (B:Finset (Fin m×Fin n)) :=
    {A:Matrix (Fin m) (Fin n) K // ∀ i j, (i,j)∉B → A i j=0}

def matrixCount (B:Finset (Fin m×Fin n)) (r:ℕ) : ℕ :=
  Nat.card {A:BoardMatrices (K:=K) B // Matrix.rank A.val=r}

def boardHit (B:Finset (Fin m×Fin n)) : ℚ[X] :=
  literalHit (Fintype.card K) m n (matrixCount (K:=K) B)

theorem lewis_morales_conjecture_6_3 (B:Finset (Fin m×Fin n)) (hm:m≤n) :
    ∀ r:ℕ, 0≤(boardHit (K:=K) B).coeff r := by
  sorry

end
end QHit
