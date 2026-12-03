module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
open scoped BigOperators Matrix
noncomputable section
namespace AllPartialPR
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000

/-- This challenge contains exactly the literal raw PR model and actual
complex Born probability definitions, with no winding or bound proof. -/
structure RawWire where
  query:Bool
  out0:Bool
  out1:Bool

def rawOutput (a:RawWire) (u:Bool) := if u then a.out1 else a.out0

def rawCount (a b:RawWire) (x y:Bool) : ℕ :=
  (if rawOutput a false=x ∧ rawOutput b (false ^^ (a.query&&b.query))=y then 1 else 0)+
  (if rawOutput a true=x ∧ rawOutput b (true ^^ (a.query&&b.query))=y then 1 else 0)

def OnePR {X Y:Type} (P:X→Y→Bool→Bool→ℝ) : Prop :=
  ∃ K:ℕ, ∃ w:Fin K→ℝ, ∃ a:Fin K→X→RawWire, ∃ b:Fin K→Y→RawWire,
    (∀ k,0≤w k) ∧ (∑ k,w k)=1 ∧
    ∀ x y u v, P x y u v =
      ∑ k,w k*((rawCount (a k x) (b k y) u v:ℝ)/2)

def hLat (z:ℝ) := (1-z^2)/(1+z^2)

def uLat (z:ℝ) := 2*z/(1+z^2)

theorem lat_unit (z:ℝ) : hLat z^2+uLat z^2=1 := by
  unfold hLat uLat
  field_simp
  ring

def Q (q:ℝ)(N r:ℕ) := q^((r:ℤ)-(N:ℤ))

def height (q:ℝ)(N r:ℕ) := hLat (Q q N r)

def radius (q:ℝ)(N r:ℕ) := uLat (Q q N r)

theorem height_radius_unit (q:ℝ) (N r:ℕ) :
    height q N r^2+radius q N r^2=1 := lat_unit _

@[ext] structure Vec2 where
  x:ℝ
  y:ℝ
  unit:x^2+y^2=1

def stereographic (r:ℝ) : Vec2 :=
  ⟨(1-r^2)/(1+r^2),2*r/(1+r^2),lat_unit r⟩

def rotate (a:Vec2) : Vec2 := ⟨-a.y,a.x,by nlinarith [a.unit]⟩

def azimuth (m j:ℕ) : Vec2 :=
  if j≤m then stereographic ((j:ℝ)/m)
  else rotate (stereographic (((j-m:ℕ):ℝ)/m))

@[ext] structure Vec3 where
  x:ℝ
  y:ℝ
  z:ℝ
  unit:x^2+y^2+z^2=1

def pole3 : Vec3 := ⟨0,0,1,by norm_num⟩

def signR (b:Bool) : ℝ := if b then 1 else -1

def pauliProj (x:Vec3) (a:Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    if i=0 then
      if j=0 then ⟨(1+signR a*x.z)/2,0⟩
      else ⟨signR a*x.x/2,-(signR a*x.y/2)⟩
    else
      if j=0 then ⟨signR a*x.x/2,signR a*x.y/2⟩
      else ⟨(1-signR a*x.z)/2,0⟩

def ket (q:ℝ) (i j:Fin 2) : ℂ :=
  if i=0 ∧ j=0 then 1 else if i=1 ∧ j=1 then (q:ℂ) else 0

def Born (q:ℝ) (x y:Vec3) (a b:Bool) : ℝ :=
  (∑ i:Fin 2,∑ j:Fin 2,∑ k:Fin 2,∑ l:Fin 2,
    star (ket q i j)*pauliProj x a i k*pauliProj y b j l*ket q k l).re /
    (1+q^2)

def rowDir (q:ℝ)(N m r j:ℕ)(alice:Bool) : Vec3 :=
  ⟨radius q N r*(azimuth m j).x,
   if alice then radius q N r*(azimuth m j).y else -radius q N r*(azimuth m j).y,
   height q N r,by
     have h := (azimuth m j).unit
     have hlat := height_radius_unit q N r
     have hp := congrArg (fun z:ℝ => radius q N r^2*z) h
     cases alice <;> simp <;> nlinarith [hp,hlat]⟩

abbrev AInput (N C:ℕ) := Fin (N+1) × Fin C

abbrev BInput (N C:ℕ) := Option (Fin N × Fin C)

def aDir (q:ℝ)(N m:ℕ) (x:AInput N (2*m)) : Vec3 :=
  rowDir q N m (2*x.1.val) x.2.val true

def bDir (q:ℝ)(N m:ℕ) (y:BInput N (2*m)) : Vec3 :=
  match y with
  | none => pole3
  | some z => rowDir q N m (2*z.1.val+1) z.2.val false

def target (q:ℝ)(N m:ℕ) : AInput N (2*m)→BInput N (2*m)→Bool→Bool→ℝ :=
  fun x y o p=>Born q (aDir q N m x) (bDir q N m y) o p

/-- Gisin 2007, section III.C question 2, in canonical Schmidt coordinates. -/
theorem palomar_main_result (q:ℝ)(hq:0<q)(h1:q<1) :
    ∃ N m:ℕ,0<N∧0<m∧¬OnePR (target q N m) := by sorry
end AllPartialPR
