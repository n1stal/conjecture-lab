module
public import GisinProof.PRWire
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section

open scoped BigOperators
namespace AllPartialPR
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000

/-- The full deterministic local model: arbitrary input bit, arbitrary Boolean
    output function of the local returned PR bit.  The two entries specify all
    Boolean functions exactly. -/
structure RawWire where
  query:Bool
  out0:Bool
  out1:Bool

def rawOutput (a:RawWire) (u:Bool) := if u then a.out1 else a.out0

def rawCount (a b:RawWire) (x y:Bool) : ℕ :=
  (if rawOutput a false=x ∧ rawOutput b (false ^^ (a.query&&b.query))=y then 1 else 0)+
  (if rawOutput a true=x ∧ rawOutput b (true ^^ (a.query&&b.query))=y then 1 else 0)

def canonical (w:RawWire) : Wire :=
  if w.out0=w.out1 then if w.out0 then 1 else 0
  else if w.query then if w.out0 then 4 else 5
  else if w.out0 then 2 else 3

theorem canonical_count (a b:RawWire) (x y:Bool) :
    rawCount a b x y=count (canonical a) (canonical b) x y := by
  rcases a with ⟨fa,a0,a1⟩
  rcases b with ⟨fb,b0,b1⟩
  cases fa <;> cases a0 <;> cases a1 <;> cases fb <;> cases b0 <;>
    cases b1 <;> cases x <;> cases y <;> decide

/-- Actual finite mixtures of unrestricted one-copy PR strategies.  A no-query
    local strategy is included by ignoring the returned box output. -/
def OnePR {X Y:Type} (P:X→Y→Bool→Bool→ℝ) : Prop :=
  ∃ K:ℕ, ∃ w:Fin K→ℝ, ∃ a:Fin K→X→RawWire, ∃ b:Fin K→Y→RawWire,
    (∀ k,0≤w k) ∧ (∑ k,w k)=1 ∧
    ∀ x y u v, P x y u v =
      ∑ k,w k*((rawCount (a k x) (b k y) u v:ℝ)/2)

theorem onePR_canonical {X Y:Type} {P:X→Y→Bool→Bool→ℝ} (h:OnePR P) :
  ∃ K:ℕ, ∃ w:Fin K→ℝ, ∃ a:Fin K→X→Wire, ∃ b:Fin K→Y→Wire,
    (∀ k,0≤w k) ∧ (∑ k,w k)=1 ∧
    ∀ x y u v, P x y u v =
      ∑ k,w k*((count (a k x) (b k y) u v:ℝ)/2) := by
  obtain ⟨K,w,a,b,hw,hs,hp⟩:=h
  refine ⟨K,w,fun k x=>canonical (a k x),fun k y=>canonical (b k y),hw,hs,?_⟩
  intro x y u v
  rw [hp x y u v]
  apply Finset.sum_congr rfl
  intro k hk
  rw [canonical_count]

#print axioms onePR_canonical
end AllPartialPR
