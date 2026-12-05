module
public import ESWeakBase
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
@[expose] public section
namespace ErdosSos1986
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def GraphK4Free {α:Type*} [DecidableEq α] (G:Finset (Finset α)) : Prop :=
  ∀ K:Finset α,K.card=4→∃ u∈K,∃ v∈K,u≠v ∧ {u,v}∉G

def GraphColorable {α:Type*} [DecidableEq α] (q:ℕ) (G:Finset (Finset α)) : Prop :=
  ∃ c:α→Fin q,∀ u v:α,u≠v→{u,v}∈G→c u≠c v

/-- 0 is the hub; 1,2,3,4,5 are in clockwise order. -/
def wheel5Edges : Finset (Finset (Fin 6)) :=
  {{0,1},{0,2},{0,3},{0,4},{0,5},{1,2},{2,3},{3,4},{4,5},{5,1}}

def wheel5Rim : Finset (Fin 6) := {1,2,3,4,5}

/-- Sixteen hub-plus-rim-majority sets, and the whole rim without the hub. -/
def wheel5Witness : Finset (Finset (Fin 6)) :=
  insert wheel5Rim (univ.filter (fun S:Finset (Fin 6)=>0∈S ∧ 3≤(S∩wheel5Rim).card))

theorem problem1_wheel_six : ∃ G F : Finset (Finset (Fin 6)),
    Uniform 2 G ∧ G.card=10 ∧ GraphK4Free G ∧ GraphColorable 4 G ∧
    ¬GraphColorable 3 G ∧ WeakOK G F ∧ F.card=17 := by
  refine ⟨wheel5Edges,wheel5Witness,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold Uniform; decide
  · decide
  · unfold GraphK4Free; decide
  · let color : Fin 6 → Fin 4 := ![3,0,1,0,1,2]
    exact ⟨color,by decide +revert⟩
  · unfold GraphColorable; decide
  · unfold WeakOK; decide
  · decide

private def wheelMask (s:Finset (Fin 6)) : ℕ := ∑ i∈s,2^i.val
/-- Each bucket contains two mutually incompatible hub rows, except bucket 16
which contains the entire rim. Other rim-only rows go into compatible buckets.
The explicit coloring avoids any enumeration over families of 64 subsets. -/
private def wheelBucket (s:Finset (Fin 6)) : ℕ :=
  ([0,0,0,1,0,2,6,3,0,4,0,5,11,6,2,7,0,8,0,9,0,10,14,11,7,12,6,13,4,14,5,15,
    0,15,3,14,0,13,1,12,0,11,7,10,3,9,13,8,13,7,15,6,12,5,9,4,8,3,11,2,10,1,16,0] : List ℕ).getD (wheelMask s) 0

private theorem wheelBucket_lt : ∀ s:Finset (Fin 6),wheelBucket s<17 := by decide
private theorem wheelBucket_separates : ∀ s t:Finset (Fin 6),s≠t→wheelBucket s=wheelBucket t→
    ∀ E∈wheel5Edges,¬E⊆s∩t := by decide

/-- The corrected *exact* value, not just a violation of the claimed upper bound. -/
theorem problem1_pentagonal_wheel_exact :
    WeakOK wheel5Edges wheel5Witness ∧ wheel5Witness.card=17 ∧
    ∀ F:Finset (Finset (Fin 6)),WeakOK wheel5Edges F→F.card≤17 := by
  refine ⟨by unfold WeakOK; decide,by decide,?_⟩
  intro F hF
  let c : F→Fin 17 := fun S=>⟨wheelBucket S.val,wheelBucket_lt _⟩
  have hc : Function.Injective c := by
    intro S T he
    apply Subtype.ext
    by_contra hn
    obtain ⟨E,hE,hsub⟩:=hF S.val S.property T.val T.property hn
    exact wheelBucket_separates _ _ hn (congrArg Fin.val he) E hE hsub
  simpa using Fintype.card_le_of_injective c hc
end ErdosSos1986
#print axioms ErdosSos1986.problem1_wheel_six
#print axioms ErdosSos1986.problem1_pentagonal_wheel_exact
