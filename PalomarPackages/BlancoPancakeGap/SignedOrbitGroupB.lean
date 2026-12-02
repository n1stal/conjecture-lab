module

public import SignedOrbit
public import SignedFlip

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
open scoped BigOperators Matrix ComplexOrder
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def orbitLabelBData : Array (Array ℕ) := #[
  #[0,1,2,3,4],
  #[1,0,2,3,4],
  #[0,1,2,4,3],
  #[1,0,2,4,3]]
def orbitLabelB (g:Fin 4)(l:Fin 5) : Fin 5 := Fin.ofNat 5 ((orbitLabelBData[g.val]!).getD l.val 0)
theorem orbitLabelB_bijective : ∀g,Function.Bijective (orbitLabelB g) := by
  intro g
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  have h : ∀g:Fin 4,∀ i j:Fin 5,orbitLabelB g i=orbitLabelB g j → i=j := by decide +kernel
  exact h g
noncomputable def orbitLabelPermB (g:Fin 4) : Perm 5 := tablePerm orbitLabelB orbitLabelB_bijective g
def orbitIdxBData : Array (Array ℕ) := #[
  #[0,24,1,25],
  #[2,26,4,28],
  #[3,27,5,29],
  #[6,30,7,31],
  #[8,32,10,34],
  #[9,33,11,35],
  #[12,36,18,42],
  #[13,37,19,43],
  #[14,38,20,44],
  #[15,39,21,45],
  #[16,40,22,46],
  #[17,41,23,47],
  #[48,54,49,55],
  #[50,56,52,58],
  #[51,57,53,59],
  #[60,62,66,68],
  #[61,63,67,69],
  #[64,65,70,71],
  #[72,78,96,102],
  #[73,79,97,103],
  #[74,80,98,104],
  #[75,81,99,105],
  #[76,82,100,106],
  #[77,83,101,107],
  #[84,86,108,110],
  #[85,87,109,111],
  #[88,89,112,113],
  #[90,92,114,116],
  #[91,93,115,117],
  #[94,95,118,119]]
def orbitIdxB (p:Fin 30×Fin 4) : Fin 120 :=
  Fin.ofNat 120 ((orbitIdxBData[p.1.val]!).getD p.2.val 0)
def orbitBackBData : Array (ℕ×ℕ) := #[(0,0),(0,2),(1,0),(2,0),(1,2),(2,2),(3,0),(3,2),(4,0),(5,0),(4,2),(5,2),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(6,2),(7,2),(8,2),(9,2),(10,2),(11,2),(0,1),(0,3),(1,1),(2,1),(1,3),(2,3),(3,1),(3,3),(4,1),(5,1),(4,3),(5,3),(6,1),(7,1),(8,1),(9,1),(10,1),(11,1),(6,3),(7,3),(8,3),(9,3),(10,3),(11,3),(12,0),(12,2),(13,0),(14,0),(13,2),(14,2),(12,1),(12,3),(13,1),(14,1),(13,3),(14,3),(15,0),(16,0),(15,1),(16,1),(17,0),(17,1),(15,2),(16,2),(15,3),(16,3),(17,2),(17,3),(18,0),(19,0),(20,0),(21,0),(22,0),(23,0),(18,1),(19,1),(20,1),(21,1),(22,1),(23,1),(24,0),(25,0),(24,1),(25,1),(26,0),(26,1),(27,0),(28,0),(27,1),(28,1),(29,0),(29,1),(18,2),(19,2),(20,2),(21,2),(22,2),(23,2),(18,3),(19,3),(20,3),(21,3),(22,3),(23,3),(24,2),(25,2),(24,3),(25,3),(26,2),(26,3),(27,2),(28,2),(27,3),(28,3),(29,2),(29,3)]
def orbitBackB (p:Fin 120):Fin 30×Fin 4 :=
 (Fin.ofNat 30 (orbitBackBData[p.val]!).1,Fin.ofNat 4 (orbitBackBData[p.val]!).2)
theorem orbitIdxB_bijective : Function.Bijective orbitIdxB := by
  have hl:∀p:Fin 30×Fin 4,orbitBackB (orbitIdxB p)=p := by decide +kernel
  have hr:∀p:Fin 120,orbitIdxB (orbitBackB p)=p := by decide +kernel
  exact ⟨(show Function.LeftInverse orbitBackB orbitIdxB from hl).injective,(show Function.RightInverse orbitBackB orbitIdxB from hr).surjective⟩
theorem orbitRelBaseB : ∀(i:Fin 30)(g:Fin 4)(l:Fin 5),
    signedTable5 (orbitIdxB (i,g)) l=signedTable5 (orbitIdxB (i,0)) (orbitLabelB g l) := by decide +kernel
theorem orbitRelB : ∀(i:Fin 30)(g h:Fin 4)(l:Fin 5),
    signedTable5 (orbitIdxB (i,xor4 g h)) l=signedTable5 (orbitIdxB (i,h)) (orbitLabelPermB g l) := by
  intro i g h l
  change signedTable5 (orbitIdxB (i,xor4 g h)) l=signedTable5 (orbitIdxB (i,h)) (orbitLabelB g l)
  have hcomp : ∀(g h:Fin 4)(l:Fin 5),
      orbitLabelB (xor4 g h) l=orbitLabelB h (orbitLabelB g l) := by decide +kernel
  rw [orbitRelBaseB i (xor4 g h),orbitRelBaseB i h,hcomp]

end Pancake
