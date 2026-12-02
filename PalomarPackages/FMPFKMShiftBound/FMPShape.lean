module
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset

/-- Strict shifted skew partition data, with zero-indexed rows.
The inner partition is extended by zeros. Nonempty rows are required;
empty rows can be dealt with by restriction to components. -/
structure Shape where
  n : ℕ
  r : ℕ
  L : ℕ → ℕ
  M : ℕ → ℕ
  hr : r ≤ n
  outer_pos : ∀ i, i < n → 0 < L i
  outer_strict : ∀ i j, i < j → j < n → L j < L i
  inner_pos : ∀ i, i < r → 0 < M i
  inner_strict : ∀ i j, i < j → j < r → M j < M i
  inner_zero : ∀ i, r ≤ i → M i = 0
  nonempty : ∀ i, i < n → M i < L i

def Shape.Connected (S : Shape) : Prop :=
  ∀ i, i + 1 < S.n → S.M i ≤ S.L (i+1)

abbrev Shape.Cell (S : Shape) := Σ i:Fin S.n, {b:Fin (S.L i.val+1) // S.M i.val < b.val}

def Shape.row {S:Shape} (x:S.Cell):ℕ := x.1.val
def Shape.relcol {S:Shape} (x:S.Cell):ℕ := x.2.val.val
def Shape.col {S:Shape} (x:S.Cell):ℕ := (Shape.row x)+(Shape.relcol x)-1

def Shape.cellLE {S:Shape} (x y:S.Cell) : Prop := (Shape.row x)≤(Shape.row y) ∧ (Shape.col x)≤(Shape.col y)

def Shape.OrderMaps (S:Shape) (t:ℕ) :=
  {f:S.Cell→Fin t // ∀ x y, Shape.cellLE x y → f x≤f y}

def Shape.orderCount (S:Shape) (t:ℕ):ℕ := Nat.card (S.OrderMaps t)

def Shape.IsOrderPolynomial (S:Shape) (P:Polynomial ℚ):Prop :=
  ∀ t:ℕ,P.eval (t:ℚ)=(S.orderCount t:ℚ)

instance (S:Shape) (t:ℕ) : Finite (S.OrderMaps t) :=
  Finite.of_injective Subtype.val Subtype.val_injective

theorem Shape.relcol_pos (S:Shape) (x:S.Cell):0<(Shape.relcol x) := by
  exact Nat.zero_lt_of_lt x.2.property

theorem Shape.relcol_le (S:Shape) (x:S.Cell):(Shape.relcol x)≤S.L (Shape.row x) := by
  have h:=x.2.val.isLt
  dsimp [Shape.relcol,Shape.row]
  omega

theorem Shape.relcol_gt_inner (S:Shape) (x:S.Cell):S.M (Shape.row x)<(Shape.relcol x) :=
  x.2.property

def Shape.mkCell (S:Shape) (i b:ℕ) (hi:i<S.n) (hb:S.M i<b) (hL:b≤S.L i):S.Cell :=
  ⟨⟨i,hi⟩,⟨⟨b,by simpa using Nat.lt_succ_of_le hL⟩,hb⟩⟩

@[simp] theorem Shape.mkCell_row (S:Shape) (i b:ℕ) (hi:i<S.n) (hb:S.M i<b) (hL:b≤S.L i):
    Shape.row (S.mkCell i b hi hb hL)=i := rfl
@[simp] theorem Shape.mkCell_relcol (S:Shape) (i b:ℕ) (hi:i<S.n) (hb:S.M i<b) (hL:b≤S.L i):
    Shape.relcol (S.mkCell i b hi hb hL)=b := rfl

theorem Shape.cellLE_iff (S:Shape) (x y:S.Cell):
    Shape.cellLE x y ↔ (Shape.row x)≤(Shape.row y) ∧ (Shape.row x)+(Shape.relcol x)≤(Shape.row y)+(Shape.relcol y) := by
  have hx:=S.relcol_pos x
  have hy:=S.relcol_pos y
  unfold Shape.cellLE Shape.col
  omega

/-- The exact shifted cell poset is a partial order. -/
theorem Shape.cellLE_refl (S:Shape) (x:S.Cell):Shape.cellLE x x := ⟨le_rfl,le_rfl⟩
theorem Shape.cellLE_trans (S:Shape) (x y z:S.Cell) (hxy:Shape.cellLE x y) (hyz:Shape.cellLE y z):
    Shape.cellLE x z := ⟨hxy.1.trans hyz.1,hxy.2.trans hyz.2⟩
theorem Shape.cellLE_antisymm (S:Shape) (x y:S.Cell) (hxy:Shape.cellLE x y) (hyx:Shape.cellLE y x):
    x=y := by
  have hr:(Shape.row x)=(Shape.row y):=le_antisymm hxy.1 hyx.1
  have hc:(Shape.col x)=(Shape.col y):=le_antisymm hxy.2 hyx.2
  have hb:(Shape.relcol x)=(Shape.relcol y):=by
    have hx:=S.relcol_pos x
    have hy:=S.relcol_pos y
    unfold Shape.col at hc
    omega
  obtain ⟨i,b⟩:=x
  obtain ⟨j,c⟩:=y
  have hrow:i=j:=Fin.ext hr
  subst j
  congr 1
  exact Subtype.ext (Fin.ext hb)
end
end FMPShifted
