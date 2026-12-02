module

public import SignedOrbitSparse
public import SignedOrbitGroupB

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

def quotNextBData:Array (Array (ℕ×ℕ)) := #[
  #[(0,0),(0,1),(12,1),(24,1),(29,3)],
  #[(1,0),(1,1),(18,1),(15,1),(26,3)],
  #[(2,0),(2,1),(19,1),(27,3),(17,3)],
  #[(3,0),(12,0),(3,1),(20,1),(28,3)],
  #[(4,0),(13,0),(24,0),(8,1),(23,3)],
  #[(5,0),(14,0),(25,0),(29,2),(11,3)],
  #[(6,0),(18,0),(6,1),(13,1),(25,3)],
  #[(7,0),(19,0),(7,1),(22,3),(16,3)],
  #[(8,0),(20,0),(15,0),(4,1),(21,3)],
  #[(9,0),(21,0),(16,0),(26,2),(9,3)],
  #[(10,0),(22,0),(27,2),(10,3),(14,3)],
  #[(11,0),(23,0),(28,2),(17,2),(5,3)],
  #[(12,0),(3,0),(0,1),(18,1),(27,3)],
  #[(13,0),(4,0),(20,0),(6,1),(22,3)],
  #[(14,0),(5,0),(21,0),(28,2),(10,3)],
  #[(15,0),(24,0),(8,0),(1,1),(19,3)],
  #[(16,0),(25,0),(9,0),(23,2),(7,3)],
  #[(17,0),(26,0),(29,2),(11,2),(2,3)],
  #[(18,0),(6,0),(1,1),(12,1),(24,3)],
  #[(19,0),(7,0),(2,1),(19,3),(15,3)],
  #[(20,0),(8,0),(13,0),(3,1),(20,3)],
  #[(21,0),(9,0),(14,0),(25,2),(8,3)],
  #[(22,0),(10,0),(22,2),(7,3),(13,3)],
  #[(23,0),(11,0),(23,2),(16,2),(4,3)],
  #[(24,0),(15,0),(4,0),(0,1),(18,3)],
  #[(25,0),(16,0),(5,0),(21,2),(6,3)],
  #[(26,0),(17,0),(26,2),(9,2),(1,3)],
  #[(27,0),(27,2),(10,2),(2,3),(12,3)],
  #[(28,0),(28,2),(11,2),(14,2),(3,3)],
  #[(29,0),(29,2),(17,2),(5,2),(0,3)]]
def quotNextB (i:Fin 30)(k:Fin 5):Fin 30×Fin 4 :=
  let p := (quotNextBData[i.val]!).getD k.val (0,0)
  (Fin.ofNat 30 p.1,Fin.ofNat 4 p.2)
theorem quotNextB_correct : ∀i k,quotNextB i k=orbitBackB (signFlip5 (orbitIdxB (i,0)) k) := by decide +kernel
theorem orbitBackB_right : ∀p:Fin 120,orbitIdxB (orbitBackB p)=p := by decide +kernel
end Pancake
