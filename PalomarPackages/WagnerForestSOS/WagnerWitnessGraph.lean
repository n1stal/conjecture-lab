module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace Wagner
open Finset

def witnessEnds : Fin 12 → Fin 8 × Fin 8 := ![(0,3),(0,6),(1,3),(1,5),(1,7),(2,3),(2,4),(2,7),(4,5),(5,6),(6,7),(0,4)]

def maskSet (m:ℕ) : Finset (Fin 12) := univ.filter fun i => m.testBit i.val

def witnessCycleMasks : List ℕ := [180,364,472,527,699,867,983,1047,1187,1403,1487,1560,1708,1908,1984,2145,2261,2317,2489,2670,2778,2818,3190,3266,3354,3502,3789,3861,4001]

def witnessCycles : Finset (Finset (Fin 12)) := witnessCycleMasks.toFinset.image maskSet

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

theorem witness_no_loops : ∀ i, (witnessEnds i).1 ≠ (witnessEnds i).2 := by decide
theorem witness_no_parallel : ∀ i j, i≠j → witnessEnds i ≠ witnessEnds j ∧
    witnessEnds i ≠ ((witnessEnds j).2,(witnessEnds j).1) := by decide

-- All bit masks are a bijective enumeration of all edge sets.
theorem maskSet_mem (m:ℕ) (i:Fin 12) : i∈maskSet m ↔ m.testBit i.val = true := by
 simp [maskSet]

end Wagner
