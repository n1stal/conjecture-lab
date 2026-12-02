module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Indicator
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace Wagner
open Finset MvPolynomial
variable {E:Type*} [Fintype E] [DecidableEq E]

def forest (cycle:Finset E→Prop) (A:Finset E) : Prop :=
  ∀ C, cycle C → ¬ C ⊆ A

instance forestDecidable (cycle:Finset E→Prop) [DecidablePred cycle] :
    DecidablePred (forest cycle) := fun _ => Fintype.decidableForallFintype

def efAvoid (e f:E) : Finset E := (univ.erase e).erase f

def aCycle (cycle:Finset E→Prop) (e f:E) (S A C:Finset E) : Prop :=
  A ⊆ efAvoid e f ∧ forest cycle A ∧ cycle C ∧
  insert e (insert f S) ⊆ C ∧ C ⊆ insert e (insert f A) ∧
  (∀ C', cycle C' → C' ⊆ insert e (insert f A) → C'=C)

instance aCycleDecidable (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (S A:Finset E) : DecidablePred (aCycle cycle e f S A) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

noncomputable def expo (A:Finset E) : E→₀ℕ := Finsupp.indicator A fun _ _ => 1

def fval (cycle:Finset E→Prop) [DecidablePred cycle] (A:Finset E) : ℤ :=
    if forest cycle A then 1 else 0

noncomputable def forestPoly (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E) (T:Finset E) :
    MvPolynomial E ℤ :=
  ∑ A∈(efAvoid e f).powerset, monomial (expo A) (fval cycle (A∪T))

noncomputable def rayleigh (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E) : MvPolynomial E ℤ :=
  forestPoly cycle e f {e} * forestPoly cycle e f {f} -
  forestPoly cycle e f ∅ * forestPoly cycle e f {e,f}

def avalue (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (c:Finset E→Finset E→ℤ) (S A C:Finset E) : ℤ :=
  if aCycle cycle e f S A C then c S C else 0

noncomputable def innerPoly (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (c:Finset E→Finset E→ℤ) (S:Finset E) : MvPolynomial E ℤ :=
  ∑ A∈(efAvoid e f).powerset, ∑ C:Finset E,
    monomial (expo (A\S)) (avalue cycle e f c S A C)

noncomputable def sosPoly (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (c:Finset E→Finset E→ℤ) : MvPolynomial E ℤ :=
  ∑ S∈(efAvoid e f).powerset, monomial (expo S) 1 * innerPoly cycle e f c S ^ 2

noncomputable def fullForestPoly (cycle:Finset E→Prop) [DecidablePred cycle] :
    MvPolynomial E ℤ :=
  ∑ A∈(univ:Finset E).powerset, monomial (expo A) (fval cycle A)

def Ssets (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E) : Finset (Finset E) :=
  (efAvoid e f).powerset.filter (fun S => ∃ C:Finset E, cycle C ∧ insert e (insert f S)⊆C)

def Asets (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)(S:Finset E) : Finset (Finset E) :=
  (efAvoid e f).powerset.filter (fun A => ∃ C:Finset E,aCycle cycle e f S A C)

noncomputable def aSetCycle (cycle:Finset E→Prop) (e f:E)(S A:Finset E) : Finset E := by
  classical
  exact if h:∃ C:Finset E,aCycle cycle e f S A C then Classical.choose h else ∅

noncomputable def literalSOS (cycle:Finset E→Prop) [DecidablePred cycle] (e f:E)
    (c:Finset E→Finset E→ℤ) : MvPolynomial E ℤ :=
  ∑ S∈Ssets cycle e f,
    monomial (expo S) 1 *
    (∑ A∈Asets cycle e f S,
      monomial (expo (A\S)) (c S (aSetCycle cycle e f S A))) ^ 2


end Wagner

namespace Wagner
open Finset MvPolynomial

def witnessEnds : Fin 12 → Fin 8 × Fin 8 := ![(0,3),(0,6),(1,3),(1,5),(1,7),(2,3),(2,4),(2,7),(4,5),(5,6),(6,7),(0,4)]

def witnessDeg (C:Finset (Fin 12)) (v:Fin 8) : ℕ :=
 (C.filter fun i => (witnessEnds i).1=v ∨ (witnessEnds i).2=v).card

def witnessSupport (C:Finset (Fin 12)) : Finset (Fin 8) :=
 univ.filter fun v => witnessDeg C v ≠ 0

/-- Edge set of a nonempty connected two-regular subgraph of a simple graph. -/
def witnessActualCycle (C:Finset (Fin 12)) : Prop :=
 C.Nonempty ∧ (∀ v:Fin 8, witnessDeg C v=0 ∨ witnessDeg C v=2) ∧
 (∀ U ∈ (witnessSupport C).powerset, U.Nonempty → U ≠ witnessSupport C →
   ∃ i∈C, ((witnessEnds i).1∈U ∧ (witnessEnds i).2∉U) ∨
           ((witnessEnds i).2∈U ∧ (witnessEnds i).1∉U))

instance witnessActualDec : DecidablePred witnessActualCycle := fun _C =>
 inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def we : Fin 12 := 10
def wf : Fin 12 := 11

theorem wagner_2012_conjecture13_false :
    ¬∃ c : Finset (Fin 12)→Finset (Fin 12)→ℤ,
      (∀ S C,c S C=1∨c S C= -1) ∧
      (pderiv we (fullForestPoly witnessActualCycle)*
        pderiv wf (fullForestPoly witnessActualCycle) -
        fullForestPoly witnessActualCycle *
          pderiv we (pderiv wf (fullForestPoly witnessActualCycle))) =
        literalSOS witnessActualCycle we wf c := by
  sorry

end Wagner
