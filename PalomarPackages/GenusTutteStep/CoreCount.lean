module
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Fintype.Powerset
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*} [_hF:Fintype E][_hD:DecidableEq E]

def coreElements (M:Matroid E):Finset E :=
  univ.filter (fun e=>M.IsNonloop e ∧ ¬M.IsColoop e)

def classOf (M:Matroid E)(e:E):Finset E :=
  (coreElements M).filter (fun f=>M.closure {f}=M.closure {e})

def coreClasses (M:Matroid E):Finset (Finset E) :=
  (coreElements M).image (classOf M)

def baseCount (M:Matroid E):ℕ := Nat.card {B:Finset E // M.IsBase (B:Set E)}

@[simp] theorem mem_coreElements {M:Matroid E}{e:E}:
    e∈coreElements M↔M.IsNonloop e∧¬M.IsColoop e:=by simp [coreElements]
@[simp] theorem mem_classOf {M:Matroid E}{e f:E}:
    f∈classOf M e↔ f∈coreElements M ∧ M.closure {f}=M.closure {e}:=by simp only [classOf,mem_filter]
@[simp] theorem coreElements_dual (M:Matroid E):coreElements M✶=coreElements M := by
  ext e
  simp only [mem_coreElements,Matroid.isNonloop_iff,Matroid.dual_isLoop_iff_isColoop,
    Matroid.dual_isColoop_iff_isLoop,Matroid.dual_ground]
  tauto

end
end GenusTutteStep
