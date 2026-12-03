module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
namespace SettingSharp
open scoped BigOperators Pointwise
noncomputable section
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
variable {I J A B D E : Type}
abbrev Beh (I J A B : Type) := I → J → A → B → ℝ

def det (a : I → A) (b : J → B) : Beh I J A B := by
  classical exact fun x y u v => if u = a x ∧ v = b y then 1 else 0

/-- Standard finite hidden-variable local behavior, with exact deterministic
responses. An arbitrary finite index type avoids artificial multiplicities. -/
def Local (p : Beh I J A B) : Prop :=
  ∃ (D : Type) (fin : Fintype D),
    letI := fin
    ∃ (w : D → ℝ) (a : D → I → A) (b : D → J → B),
      (∀ d, 0 ≤ w d) ∧ (∑ d, w d) = 1 ∧ p = ∑ d, w d • det (a d) (b d)

/-- Delete precisely one Bob setting; this is a linear map of the raw joint
probability tables, not only a marginal or equality-score projection. -/
abbrev Delete (y : J) := {z : J // z ≠ y}

def restrict (y : J) : Beh I J A B →ₗ[ℝ] Beh I (Delete y) A B where
  toFun p := fun x z a b => p x z.val a b
  map_add' p q := rfl
  map_smul' t p := rfl


open scoped Classical
/-- Actual finite-dimensional tensor-product real projective model.
The bipartite pure state is `∑d ampl d |d,d⟩`. Rows of each measurement
matrix are an orthonormal basis, grouped by the reported local label.
Real orthonormal bases and states also define complex quantum PVMs. -/
structure RealModel (I J A B D : Type) [Fintype D] where
  ampl : D → ℝ
  basisA : I → D → D → ℝ
  basisB : J → D → D → ℝ
  labelA : I → D → A
  labelB : J → D → B
  norm : (∑ d, (ampl d)^2)=1
  orthA : ∀ x i j, (∑ d,basisA x i d * basisA x j d)=if i=j then 1 else 0
  orthB : ∀ y i j, (∑ d,basisB y i d * basisB y j d)=if i=j then 1 else 0

variable [Fintype D]

def RealModel.amp (M : RealModel I J A B D) (x : I) (y : J) (i j : D) : ℝ :=
  ∑ d, M.ampl d * M.basisA x i d * M.basisB y j d

def RealModel.born (M : RealModel I J A B D) : Beh I J A B := by
  classical exact fun x y a b =>
    ∑ i:D,∑ j:D,if a=M.labelA x i ∧ b=M.labelB y j then (M.amp x y i j)^2 else 0

/-- This existential uses actual tensor-product amplitudes and normalized
projective measurements, with no correlation relaxation. -/
def RealQuantum (p : Beh I J A B) : Prop :=
  ∃ (D : Type) (fin : Fintype D) (M : @RealModel I J A B D fin),
    @RealModel.born I J A B D fin M = p


def cutoff (X A:ℕ):ℕ:=A^X-X*(A-1)


theorem palomar_main_result (X A B:ℕ)(hx:2≤X)(ha:2≤A)(hb:2≤B):
    ∃ p:Beh (Fin X) (Fin (cutoff X A)) (Fin A) (Fin B),
      RealQuantum p ∧ ¬Local p ∧
      (∀ y:Fin (cutoff X A),Local (restrict y p)) ∧
      (∀ S:Set (Fin (cutoff X A)),S≠Set.univ→
          Local (fun x (y:S) a b=>p x y.val a b)):= by sorry
end
end SettingSharp
