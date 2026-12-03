module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Complex.BigOperators
@[expose] public section
namespace OutcomeEquality
open scoped BigOperators
noncomputable section
abbrev I:=Fin 10
abbrev O:=Fin 4
abbrev E:=(I×I)→ℝ
abbrev Table:=I→I→O→O→ℝ
def plus:List (I×I):=[(0,1),(1,2),(2,3),(5,5),(8,7),(9,9)]
def minus:List (I×I):=((1,0) :: (3,0) :: (6,0) :: (8,0) :: (9,0) :: (0,3) :: (0,4) :: (6,1) :: (0,8) :: (9,1) :: (5,2) :: (6,2) :: (7,2) :: (1,9) :: (4,3) :: (6,3) :: (2,6) :: (2,9) :: (7,4) :: (8,4) :: (9,4) :: (3,6) :: (3,7) :: (3,8) :: (3,9) :: (4,5) :: (4,7) :: (4,9) :: (5,8) :: (5,9) :: (6,9) :: (7,6) :: (7,9) :: (9,6) :: (8,9) :: (9,8) :: [])
def value (z:E):ℝ:=(plus.map z).sum-(minus.map z).sum
def project (p:Table):E:=fun e=>∑c,p e.1 e.2 c c
def valP (p:Table):ℝ:=value (project p)
def detTab (a b:I→O):Table:=fun x y i j=>if i=a x ∧ j=b y then 1 else 0
def fullPoly:Set Table:=convexHull ℝ {p|∃a b:I→O,p=detTab a b}
def eqLocal:Set E:=project '' fullPoly
def eface:Set E:={z|z∈eqLocal ∧ value z=5}
def fface:Set Table:={p|p∈fullPoly ∧ valP p=5}
def distribution (p:Table):Prop:=
  (∀i j c d,0≤p i j c d)∧(∀i j,∑c,∑d,p i j c d=1)
def nosig (p:Table):Prop:=distribution p ∧
  (∀i j j' c,∑d,p i j c d=∑d,p i j' c d) ∧ (∀i i' j d,∑c,p i j c d=∑c,p i' j c d)
def born (m n:ℕ) (p:Table):Prop:=
  ∃ psi:Fin m→Fin n→ℂ, ∃ A:I→Fin m→Fin m→ℂ,∃ B:I→Fin n→Fin n→ℂ,
  ∃ La:I→Fin m→O,∃ Lb:I→Fin n→O,
  (∑s,∑t,Complex.normSq (psi s t))=1 ∧
  (∀i a b,(∑s,star (A i a s)*A i b s)=if a=b then 1 else 0) ∧
  (∀j a b,(∑t,star (B j a t)*B j b t)=if a=b then 1 else 0) ∧
  (∀i j c d,p i j c d=∑a,∑b,if La i a=c ∧ Lb j b=d then
    Complex.normSq (∑s,∑t,psi s t*star (A i a s)*star (B j b t)) else 0)
def quantum (p:Table):Prop:=distribution p ∧ ∃m n:ℕ,born m n p
def scores (S:Set Table):Set ℝ:=valP '' S
/-- The exact public proposition, defined independently of all proof modules. -/
def resultStatement:Prop:=
    Module.finrank ℝ (vectorSpan ℝ fullPoly)=960 ∧
    Module.finrank ℝ (vectorSpan ℝ fface)=959 ∧
    Module.finrank ℝ (vectorSpan ℝ eqLocal)=100 ∧
    Module.finrank ℝ (vectorSpan ℝ eface)=99 ∧
    project '' fface=eface ∧ IsGreatest (value '' eqLocal) 5 ∧
    IsGreatest (scores {p|quantum p}) 6 ∧ IsGreatest (scores {p|nosig p}) 6 ∧
    IsGreatest (scores {p|distribution p}) 6 ∧
    (∃p:Table, born 4 4 p ∧ nosig p ∧ valP p=6)
/-- Statement hole for the comparator only; the solution does not import this module. -/
theorem fhzg_strict_gap_counterexample:resultStatement:=by
  sorry
end
end OutcomeEquality
