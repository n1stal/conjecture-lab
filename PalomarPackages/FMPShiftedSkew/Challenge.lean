module
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Factorial.Basic
@[expose] public section
namespace FMPShifted
open Finset Polynomial
noncomputable section

/-- All shifted skew diagrams, allowing empty rows and the empty diagram.
The outer and inner partitions are strict with trailing zeros in the inner one. -/
structure RawShape where
  n:ℕ
  r:ℕ
  L:ℕ→ℕ
  M:ℕ→ℕ
  hr:r≤ n
  outer_pos:∀i,i< n→0< L i
  outer_strict:∀i j,i< j→j< n→L j< L i
  inner_pos:∀i,i< r→0< M i
  inner_strict:∀i j,i< j→j< r→M j< M i
  inner_zero:∀i,r≤ i→M i=0
  included:∀i,i< n→M i≤ L i

abbrev RawShape.Cell (S:RawShape):=Σ i:Fin S.n,{b:Fin (S.L i.val+ 1)//S.M i.val< b.val}

def RawShape.row {S:RawShape}(x:S.Cell):ℕ:=x.1.val
def RawShape.relcol {S:RawShape}(x:S.Cell):ℕ:=x.2.val.val
def RawShape.col {S:RawShape}(x:S.Cell):ℕ:=RawShape.row x+ RawShape.relcol x-1
def RawShape.cellLE {S:RawShape}(x y:S.Cell):Prop:=RawShape.row x≤ RawShape.row y∧RawShape.col x≤ RawShape.col y

def RawShape.OrderMaps (S:RawShape)(t:ℕ):=
  {f:S.Cell→Fin t//∀x y,RawShape.cellLE x y→f x≤ f y}
def RawShape.orderCount (S:RawShape)(t:ℕ):ℕ:=Nat.card (S.OrderMaps t)
def RawShape.IsOrderPolynomial (S:RawShape)(P:ℚ[X]):Prop:=
  ∀t:ℕ,P.eval (t:ℚ)=(S.orderCount t:ℚ)

/-- Literal factorial-scaled assertion of Ferroni--Morales--Panova
Conjecture 7.10 for the whole shifted-skew class. -/
theorem conjecture_7_10_scaled_exact (S:RawShape) (P:ℚ[X])
    (hP:S.IsOrderPolynomial P) (j:ℕ):
    ∃ z:ℕ, ((Nat.card S.Cell).factorial:ℚ)*P.coeff j=z := by sorry

/-- The actual counting polynomial exists and all factorial-scaled coefficients
are nonnegative integers. -/
theorem conjecture_7_10_exists_exact (S:RawShape):
    ∃ P:ℚ[X], S.IsOrderPolynomial P ∧
      ∀ j:ℕ, ∃ z:ℕ, ((Nat.card S.Cell).factorial:ℚ)*P.coeff j=z := by sorry

end
end FMPShifted
