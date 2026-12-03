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
namespace AllPartialPR.Statement

/-!
# Literal statement of Gisin's 2007 Q2
All geometric coordinates are ordinary product types with no embedded proof
terms. This is solely to make the separately compiled statement structurally
stable under Comparator. The solution proves exact correspondence with the
canonical unit-vector/PVM/Born model, including its actual state and the
full deterministic Boolean PR wiring model. No assumption of a specialized
correlation formula or a restricted class of wirings is made.
-/

/-- Local query bit, output if returned bit is false, output if true. -/
abbrev RawWire := Bool × Bool × Bool

def rawOutput (a:RawWire) (u:Bool) : Bool := if u then a.2.2 else a.2.1

/-- Twice the exact event probability of one fair PR pair:
Bob's returned bit is Alice's returned bit XOR both query bits. -/
def rawCount (a b:RawWire) (x y:Bool) : ℕ :=
  (if rawOutput a false=x ∧ rawOutput b (false ^^ (a.1&&b.1))=y then 1 else 0)+
  (if rawOutput a true=x ∧ rawOutput b (true ^^ (a.1&&b.1))=y then 1 else 0)

/-- All finite convex mixtures of arbitrary deterministic local one-PR
wirings. On finite settings any randomized protocol is such a mixture by
conditioning and grouping the finitely many deterministic strategies. -/
def OnePR {X Y:Type} (P:X→Y→Bool→Bool→ℝ) : Prop :=
  ∃ K:ℕ, ∃ w:Fin K→ℝ, ∃ a:Fin K→X→RawWire, ∃ b:Fin K→Y→RawWire,
    (∀ k,0≤w k) ∧ (∑ k,w k)=1 ∧
    ∀ x y u v, P x y u v =
      ∑ k,w k*((rawCount (a k x) (b k y) u v:ℝ)/2)

/-- Rational latitude coordinates of a unit direction. -/
def hLat (z:ℝ) : ℝ := (1-z^2)/(1+z^2)

def uLat (z:ℝ) : ℝ := 2*z/(1+z^2)

def Q (q:ℝ)(N r:ℕ) : ℝ := q^((r:ℤ)-(N:ℤ))

def height (q:ℝ)(N r:ℕ) : ℝ := hLat (Q q N r)

def radius (q:ℝ)(N r:ℕ) : ℝ := uLat (Q q N r)

/-- Plane direction coordinates (x,y), without proof fields. -/
abbrev Vec2 := ℝ × ℝ

/-- Rational stereographic parametrization of the unit circle. -/
def stereographic (r:ℝ) : Vec2 :=
  ((1-r^2)/(1+r^2),2*r/(1+r^2))

def rotate (a:Vec2) : Vec2 := (-a.2,a.1)

/-- Two stereographic quarter arcs forming a half-circle. -/
def azimuth (m j:ℕ) : Vec2 :=
  if j≤m then stereographic ((j:ℝ)/m)
  else rotate (stereographic (((j-m:ℕ):ℝ)/m))

/-- Bloch coordinates (x,y,z), without proof fields. -/
abbrev Vec3 := ℝ × ℝ × ℝ

def pole3 : Vec3 := (0,0,1)

def signR (b:Bool) : ℝ := if b then 1 else -1

/-- Actual complex Pauli qubit measurement projector (I+a x.sigma)/2.
The supplied finite direction formulas have unit Euclidean length. -/
def pauliProj (x:Vec3) (a:Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    if i.val=0 then
      if j.val=0 then ⟨(1+signR a*x.2.2)/2,0⟩
      else ⟨signR a*x.1/2,-(signR a*x.2.1/2)⟩
    else
      if j.val=0 then ⟨signR a*x.1/2,signR a*x.2.1/2⟩
      else ⟨(1-signR a*x.2.2)/2,0⟩

/-- Unnormalized pure Schmidt ket |00>+q|11>. -/
def ket (q:ℝ) (i j:Fin 2) : ℂ :=
  if i.val=0 ∧ j.val=0 then 1 else if i.val=1 ∧ j.val=1 then (q:ℂ) else 0

/-- Literal complex Born expectation, divided by the squared ket norm. -/
def Born (q:ℝ) (x y:Vec3) (a b:Bool) : ℝ :=
  (∑ i:Fin 2,∑ j:Fin 2,∑ k:Fin 2,∑ l:Fin 2,
    star (ket q i j)*pauliProj x a i k*pauliProj y b j l*ket q k l).re /
    (1+q^2)

/-- One latitude/azimuth grid direction, with Bob's y-reflection. -/
def rowDir (q:ℝ)(N m r j:ℕ)(alice:Bool) : Vec3 :=
  (radius q N r*(azimuth m j).1,
   if alice then radius q N r*(azimuth m j).2 else -radius q N r*(azimuth m j).2,
   height q N r)

/-- Alice has the even latitude rows; Bob the odd rows and pole. -/
abbrev AInput (N C:ℕ) := Fin (N+1) × Fin C

abbrev BInput (N C:ℕ) := Option (Fin N × Fin C)

def aDir (q:ℝ)(N m:ℕ) (x:AInput N (2*m)) : Vec3 :=
  rowDir q N m (2*x.1.val) x.2.val true

def bDir (q:ℝ)(N m:ℕ) (y:BInput N (2*m)) : Vec3 :=
  y.elim pole3 (fun z=>rowDir q N m (2*z.1.val+1) z.2.val false)

/-- Actual finite joint probability table of the given measurements on the
pure state, with no proxy probability expression. -/
def target (q:ℝ)(N m:ℕ) : AInput N (2*m)→BInput N (2*m)→Bool→Bool→ℝ :=
  fun x y o p=>Born q (aDir q N m x) (bDir q N m y) o p

end AllPartialPR.Statement

namespace AllPartialPR

/-- Gisin 2007, Section III.C item 2. For every 0<q<1 there exist
finite actual binary projective measurement sets on the normalized
Schmidt state whose full Born table cannot be simulated by shared
randomness and at most one PR box without communication. -/
theorem palomar_main_result (q:ℝ)(hq:0<q)(h1:q<1) :
    ∃ N m:ℕ,0<N∧0<m∧¬Statement.OnePR (Statement.target q N m) := by sorry
end AllPartialPR
