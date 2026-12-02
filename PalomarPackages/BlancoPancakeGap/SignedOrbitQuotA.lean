module

public import SignedOrbitSparse
public import SignedOrbitGroupA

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

def quotNextAData:Array (Array (ℕ×ℕ)) := #[
  #[(0,0),(0,1),(12,1),(18,3),(29,3)],
  #[(1,0),(1,1),(13,1),(27,1),(23,3)],
  #[(2,0),(2,1),(24,1),(21,1),(20,3)],
  #[(3,0),(12,0),(3,1),(14,3),(28,3)],
  #[(4,0),(13,0),(4,1),(25,1),(22,3)],
  #[(5,0),(14,0),(18,2),(5,3),(26,3)],
  #[(6,0),(15,0),(19,2),(29,2),(11,3)],
  #[(7,0),(16,0),(27,0),(10,1),(17,3)],
  #[(8,0),(17,0),(28,0),(23,2),(8,3)],
  #[(9,0),(24,0),(9,1),(16,1),(19,3)],
  #[(10,0),(25,0),(21,0),(7,1),(15,3)],
  #[(11,0),(26,0),(22,0),(20,2),(6,3)],
  #[(12,0),(3,0),(0,1),(12,3),(27,3)],
  #[(13,0),(4,0),(1,1),(24,1),(21,3)],
  #[(14,0),(5,0),(14,2),(3,3),(25,3)],
  #[(15,0),(6,0),(15,2),(28,2),(10,3)],
  #[(16,0),(7,0),(25,0),(9,1),(16,3)],
  #[(17,0),(8,0),(26,0),(22,2),(7,3)],
  #[(18,0),(18,2),(5,2),(0,3),(24,3)],
  #[(19,0),(19,2),(6,2),(26,2),(9,3)],
  #[(20,0),(20,2),(29,2),(11,2),(2,3)],
  #[(21,0),(27,0),(10,0),(2,1),(13,3)],
  #[(22,0),(28,0),(11,0),(17,2),(4,3)],
  #[(23,0),(29,0),(23,2),(8,2),(1,3)],
  #[(24,0),(9,0),(2,1),(13,1),(18,3)],
  #[(25,0),(10,0),(16,0),(4,1),(14,3)],
  #[(26,0),(11,0),(17,0),(19,2),(5,3)],
  #[(27,0),(21,0),(7,0),(1,1),(12,3)],
  #[(28,0),(22,0),(8,0),(15,2),(3,3)],
  #[(29,0),(23,0),(20,2),(6,2),(0,3)]]
def quotNextA (i:Fin 30)(k:Fin 5):Fin 30×Fin 4 :=
  let p := (quotNextAData[i.val]!).getD k.val (0,0)
  (Fin.ofNat 30 p.1,Fin.ofNat 4 p.2)
theorem quotNextA_correct : ∀i k,quotNextA i k=orbitBackA (signFlip5 (orbitIdxA (i,0)) k) := by decide +kernel
theorem orbitBackA_right : ∀p:Fin 120,orbitIdxA (orbitBackA p)=p := by decide +kernel
end Pancake
