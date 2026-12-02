module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Fintype.Sigma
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

def boardSupport (B:Finset (Fin m×Fin n)) (i:Fin m) :
    Submodule K (Fin n→K) := Pi.spanSubset K {j | (i,j)∈B}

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

noncomputable section
variable {K V:Type*} [hK:Field K] [hFK:Fintype K] [hV:AddCommGroup V] [hM:Module K V] [hFV:Fintype V]

noncomputable def tail {m:ℕ} (U:Fin (m+1)→Submodule K V) : Fin m→Submodule K V :=
  fun i=>U i.succ
abbrev ProjectiveLine (K V:Type*) [hK:Field K] [hV:AddCommGroup V] [hM:Module K V] :=
  {L:Submodule K V // Module.finrank K L=1}

def lineImageRows {m:ℕ} (U:Fin m→Submodule K V) (L:Submodule K V) :
    Fin m→Submodule K (V⧸L) := fun i => (U i).map L.mkQ

def containedCount {m:ℕ} (U:Fin m→Submodule K V) (L:Submodule K V) : ℕ :=
  (univ.filter fun i=> L≤U i).card

end

noncomputable section
universe u v
variable {K:Type u} [hK:Field K] [hFK:Fintype K]
def hitDelta {V:Type v} [hV:AddCommGroup V] [hM:Module K V] {m:ℕ}
    (U:Fin (m+1)→Submodule K V) (L:ProjectiveLine K V):ℕ :=
  if L.val≤U 0 then 1 else 0

/-- Decorated quotient-line histories. Each line is a geometric choice, and the
decoration is an actual tuple of field elements, not a cardinality surrogate. -/
def HitHistory (m:ℕ) {V:Type v} [hV:AddCommGroup V] [hM:Module K V]
    (U:Fin m→Submodule K V) (i:ℕ) : Type (max u v) :=
  @Nat.rec ( fun k => ∀ {V:Type v} [_hV:AddCommGroup V] [_hM:Module K V],
      (U:Fin k→Submodule K V) → (i:ℕ) → Type (max u v))
    (fun {_V} [_hV:AddCommGroup _V] [_hM:Module K _V] _U i => ULift.{max u v} (Fin (if i=0 then 1 else 0)))
    (fun k rec {V} [_hV:AddCommGroup V] [_hM:Module K V] U i =>
      Σ L:ProjectiveLine K V,
        rec (lineImageRows (tail U) L.val) (i-hitDelta U L) ×
          (Fin (k-(i-hitDelta U L)+containedCount (tail U) L.val)→K) ×
          ULift.{max u v} (Fin (if hitDelta U L ≤ i then 1 else 0)))
    m V hV hM U i

end

noncomputable section
variable {K:Type u} [hK:Field K] [hF:Fintype K]
theorem lewis_morales_question_6_1 {m n:ℕ}
    (B:Finset (Fin m×Fin n)) (hm:m≤n) (i:ℕ) :
    Finite (HitHistory m (boardSupport (K:=K) B) i) ∧
      (boardHit (K:=K) B).coeff i =
        (Nat.card (HitHistory m (boardSupport (K:=K) B) i):ℚ) := by
  sorry

end
end QHit
