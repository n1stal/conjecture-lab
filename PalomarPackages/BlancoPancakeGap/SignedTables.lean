module

public import SignedFiniteBase

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators Matrix ComplexConjugate ComplexOrder
open Finset Complex Matrix
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def signedTable2Data : Array (Array ℕ) := #[
  #[0,1],
  #[1,0]]
def signedTable2 (i:Fin 2) (j:Fin 2) : Fin 2 :=
  Fin.ofNat 2 ((signedTable2Data[i.val]!).getD j.val 0)
theorem signedTable2_bijective : ∀i, Function.Bijective (signedTable2 i) := by
  intro i
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  have h : ∀i : Fin 2, ∀ a b : Fin 2, signedTable2 i a = signedTable2 i b → a=b := by decide +kernel
  exact h i
theorem signedTable2_injective : Function.Injective signedTable2 := by
  have h : ∀i j : Fin 2, (∀a:Fin 2,signedTable2 i a=signedTable2 j a) → i=j := by decide +kernel
  intro i j he
  exact h i j (fun a=>congrFun he a)

def signedTable3Data : Array (Array ℕ) := #[
  #[0,1,2],
  #[0,2,1],
  #[1,0,2],
  #[2,0,1],
  #[1,2,0],
  #[2,1,0]]
def signedTable3 (i:Fin 6) (j:Fin 3) : Fin 3 :=
  Fin.ofNat 3 ((signedTable3Data[i.val]!).getD j.val 0)
theorem signedTable3_bijective : ∀i, Function.Bijective (signedTable3 i) := by
  intro i
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  have h : ∀i : Fin 6, ∀ a b : Fin 3, signedTable3 i a = signedTable3 i b → a=b := by decide +kernel
  exact h i
theorem signedTable3_injective : Function.Injective signedTable3 := by
  have h : ∀i j : Fin 6, (∀a:Fin 3,signedTable3 i a=signedTable3 j a) → i=j := by decide +kernel
  intro i j he
  exact h i j (fun a=>congrFun he a)

def signedTable4Data : Array (Array ℕ) := #[
  #[0,1,2,3],
  #[0,1,3,2],
  #[0,2,1,3],
  #[0,3,1,2],
  #[0,2,3,1],
  #[0,3,2,1],
  #[1,0,2,3],
  #[1,0,3,2],
  #[2,0,1,3],
  #[3,0,1,2],
  #[2,0,3,1],
  #[3,0,2,1],
  #[1,2,0,3],
  #[1,3,0,2],
  #[2,1,0,3],
  #[3,1,0,2],
  #[2,3,0,1],
  #[3,2,0,1],
  #[1,2,3,0],
  #[1,3,2,0],
  #[2,1,3,0],
  #[3,1,2,0],
  #[2,3,1,0],
  #[3,2,1,0]]
def signedTable4 (i:Fin 24) (j:Fin 4) : Fin 4 :=
  Fin.ofNat 4 ((signedTable4Data[i.val]!).getD j.val 0)
theorem signedTable4_bijective : ∀i, Function.Bijective (signedTable4 i) := by
  intro i
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  have h : ∀i : Fin 24, ∀ a b : Fin 4, signedTable4 i a = signedTable4 i b → a=b := by decide +kernel
  exact h i
theorem signedTable4_injective : Function.Injective signedTable4 := by
  have h : ∀i j : Fin 24, (∀a:Fin 4,signedTable4 i a=signedTable4 j a) → i=j := by decide +kernel
  intro i j he
  exact h i j (fun a=>congrFun he a)

def signedTable5Data : Array (Array ℕ) := #[
  #[0,1,2,3,4],
  #[0,1,2,4,3],
  #[0,1,3,2,4],
  #[0,1,4,2,3],
  #[0,1,3,4,2],
  #[0,1,4,3,2],
  #[0,2,1,3,4],
  #[0,2,1,4,3],
  #[0,3,1,2,4],
  #[0,4,1,2,3],
  #[0,3,1,4,2],
  #[0,4,1,3,2],
  #[0,2,3,1,4],
  #[0,2,4,1,3],
  #[0,3,2,1,4],
  #[0,4,2,1,3],
  #[0,3,4,1,2],
  #[0,4,3,1,2],
  #[0,2,3,4,1],
  #[0,2,4,3,1],
  #[0,3,2,4,1],
  #[0,4,2,3,1],
  #[0,3,4,2,1],
  #[0,4,3,2,1],
  #[1,0,2,3,4],
  #[1,0,2,4,3],
  #[1,0,3,2,4],
  #[1,0,4,2,3],
  #[1,0,3,4,2],
  #[1,0,4,3,2],
  #[2,0,1,3,4],
  #[2,0,1,4,3],
  #[3,0,1,2,4],
  #[4,0,1,2,3],
  #[3,0,1,4,2],
  #[4,0,1,3,2],
  #[2,0,3,1,4],
  #[2,0,4,1,3],
  #[3,0,2,1,4],
  #[4,0,2,1,3],
  #[3,0,4,1,2],
  #[4,0,3,1,2],
  #[2,0,3,4,1],
  #[2,0,4,3,1],
  #[3,0,2,4,1],
  #[4,0,2,3,1],
  #[3,0,4,2,1],
  #[4,0,3,2,1],
  #[1,2,0,3,4],
  #[1,2,0,4,3],
  #[1,3,0,2,4],
  #[1,4,0,2,3],
  #[1,3,0,4,2],
  #[1,4,0,3,2],
  #[2,1,0,3,4],
  #[2,1,0,4,3],
  #[3,1,0,2,4],
  #[4,1,0,2,3],
  #[3,1,0,4,2],
  #[4,1,0,3,2],
  #[2,3,0,1,4],
  #[2,4,0,1,3],
  #[3,2,0,1,4],
  #[4,2,0,1,3],
  #[3,4,0,1,2],
  #[4,3,0,1,2],
  #[2,3,0,4,1],
  #[2,4,0,3,1],
  #[3,2,0,4,1],
  #[4,2,0,3,1],
  #[3,4,0,2,1],
  #[4,3,0,2,1],
  #[1,2,3,0,4],
  #[1,2,4,0,3],
  #[1,3,2,0,4],
  #[1,4,2,0,3],
  #[1,3,4,0,2],
  #[1,4,3,0,2],
  #[2,1,3,0,4],
  #[2,1,4,0,3],
  #[3,1,2,0,4],
  #[4,1,2,0,3],
  #[3,1,4,0,2],
  #[4,1,3,0,2],
  #[2,3,1,0,4],
  #[2,4,1,0,3],
  #[3,2,1,0,4],
  #[4,2,1,0,3],
  #[3,4,1,0,2],
  #[4,3,1,0,2],
  #[2,3,4,0,1],
  #[2,4,3,0,1],
  #[3,2,4,0,1],
  #[4,2,3,0,1],
  #[3,4,2,0,1],
  #[4,3,2,0,1],
  #[1,2,3,4,0],
  #[1,2,4,3,0],
  #[1,3,2,4,0],
  #[1,4,2,3,0],
  #[1,3,4,2,0],
  #[1,4,3,2,0],
  #[2,1,3,4,0],
  #[2,1,4,3,0],
  #[3,1,2,4,0],
  #[4,1,2,3,0],
  #[3,1,4,2,0],
  #[4,1,3,2,0],
  #[2,3,1,4,0],
  #[2,4,1,3,0],
  #[3,2,1,4,0],
  #[4,2,1,3,0],
  #[3,4,1,2,0],
  #[4,3,1,2,0],
  #[2,3,4,1,0],
  #[2,4,3,1,0],
  #[3,2,4,1,0],
  #[4,2,3,1,0],
  #[3,4,2,1,0],
  #[4,3,2,1,0]]
def signedTable5 (i:Fin 120) (j:Fin 5) : Fin 5 :=
  Fin.ofNat 5 ((signedTable5Data[i.val]!).getD j.val 0)
theorem signedTable5_bijective : ∀i, Function.Bijective (signedTable5 i) := by
  intro i
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  have h : ∀i : Fin 120, ∀ a b : Fin 5, signedTable5 i a = signedTable5 i b → a=b := by decide +kernel
  exact h i
theorem signedTable5_injective : Function.Injective signedTable5 := by
  have h : ∀i j : Fin 120, (∀a:Fin 5,signedTable5 i a=signedTable5 j a) → i=j := by decide +kernel
  intro i j he
  exact h i j (fun a=>congrFun he a)
end Pancake
