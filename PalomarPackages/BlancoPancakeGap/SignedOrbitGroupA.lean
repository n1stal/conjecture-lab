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

def orbitLabelAData : Array (Array ℕ) := #[
  #[0,1,2,3,4],
  #[1,0,2,3,4],
  #[0,1,3,2,4],
  #[1,0,3,2,4]]
def orbitLabelA (g:Fin 4)(l:Fin 5) : Fin 5 := Fin.ofNat 5 ((orbitLabelAData[g.val]!).getD l.val 0)
theorem orbitLabelA_bijective : ∀g,Function.Bijective (orbitLabelA g) := by
  intro g
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  have h : ∀g:Fin 4,∀ i j:Fin 5,orbitLabelA g i=orbitLabelA g j → i=j := by decide +kernel
  exact h g
noncomputable def orbitLabelPermA (g:Fin 4) : Perm 5 := tablePerm orbitLabelA orbitLabelA_bijective g
def orbitIdxAData : Array (Array ℕ) := #[
  #[0,24,2,26],
  #[1,25,3,27],
  #[4,28,5,29],
  #[6,30,12,36],
  #[7,31,13,37],
  #[8,32,14,38],
  #[9,33,15,39],
  #[10,34,16,40],
  #[11,35,17,41],
  #[18,42,19,43],
  #[20,44,22,46],
  #[21,45,23,47],
  #[48,54,72,78],
  #[49,55,73,79],
  #[50,56,74,80],
  #[51,57,75,81],
  #[52,58,76,82],
  #[53,59,77,83],
  #[60,62,84,86],
  #[61,63,85,87],
  #[64,65,88,89],
  #[66,68,90,92],
  #[67,69,91,93],
  #[70,71,94,95],
  #[96,102,97,103],
  #[98,104,100,106],
  #[99,105,101,107],
  #[108,110,114,116],
  #[109,111,115,117],
  #[112,113,118,119]]
def orbitIdxA (p:Fin 30×Fin 4) : Fin 120 :=
  Fin.ofNat 120 ((orbitIdxAData[p.1.val]!).getD p.2.val 0)
def orbitBackAData : Array (ℕ×ℕ) := #[(0,0),(1,0),(0,2),(1,2),(2,0),(2,2),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(3,2),(4,2),(5,2),(6,2),(7,2),(8,2),(9,0),(9,2),(10,0),(11,0),(10,2),(11,2),(0,1),(1,1),(0,3),(1,3),(2,1),(2,3),(3,1),(4,1),(5,1),(6,1),(7,1),(8,1),(3,3),(4,3),(5,3),(6,3),(7,3),(8,3),(9,1),(9,3),(10,1),(11,1),(10,3),(11,3),(12,0),(13,0),(14,0),(15,0),(16,0),(17,0),(12,1),(13,1),(14,1),(15,1),(16,1),(17,1),(18,0),(19,0),(18,1),(19,1),(20,0),(20,1),(21,0),(22,0),(21,1),(22,1),(23,0),(23,1),(12,2),(13,2),(14,2),(15,2),(16,2),(17,2),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,2),(19,2),(18,3),(19,3),(20,2),(20,3),(21,2),(22,2),(21,3),(22,3),(23,2),(23,3),(24,0),(24,2),(25,0),(26,0),(25,2),(26,2),(24,1),(24,3),(25,1),(26,1),(25,3),(26,3),(27,0),(28,0),(27,1),(28,1),(29,0),(29,1),(27,2),(28,2),(27,3),(28,3),(29,2),(29,3)]
def orbitBackA (p:Fin 120):Fin 30×Fin 4 :=
 (Fin.ofNat 30 (orbitBackAData[p.val]!).1,Fin.ofNat 4 (orbitBackAData[p.val]!).2)
theorem orbitIdxA_bijective : Function.Bijective orbitIdxA := by
  have hl:∀p:Fin 30×Fin 4,orbitBackA (orbitIdxA p)=p := by decide +kernel
  have hr:∀p:Fin 120,orbitIdxA (orbitBackA p)=p := by decide +kernel
  exact ⟨(show Function.LeftInverse orbitBackA orbitIdxA from hl).injective,(show Function.RightInverse orbitBackA orbitIdxA from hr).surjective⟩
theorem orbitRelBaseA : ∀(i:Fin 30)(g:Fin 4)(l:Fin 5),
    signedTable5 (orbitIdxA (i,g)) l=signedTable5 (orbitIdxA (i,0)) (orbitLabelA g l) := by decide +kernel
theorem orbitRelA : ∀(i:Fin 30)(g h:Fin 4)(l:Fin 5),
    signedTable5 (orbitIdxA (i,xor4 g h)) l=signedTable5 (orbitIdxA (i,h)) (orbitLabelPermA g l) := by
  intro i g h l
  change signedTable5 (orbitIdxA (i,xor4 g h)) l=signedTable5 (orbitIdxA (i,h)) (orbitLabelA g l)
  have hcomp : ∀(g h:Fin 4)(l:Fin 5),
      orbitLabelA (xor4 g h) l=orbitLabelA h (orbitLabelA g l) := by decide +kernel
  rw [orbitRelBaseA i (xor4 g h),orbitRelBaseA i h,hcomp]

end Pancake
