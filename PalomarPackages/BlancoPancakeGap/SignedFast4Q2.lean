module

public import SignedFlip
public import SignedData4Q2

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

def signValue4Q2Data : Array (Array ℤ) := #[
  #[-1,1,1,1],
  #[-1,1,1,1],
  #[-1,-1,1,1],
  #[-1,-1,-1,1],
  #[-1,-1,1,1],
  #[-1,-1,-1,1],
  #[-1,1,1,1],
  #[-1,1,1,1],
  #[-1,-1,1,1],
  #[-1,-1,-1,1],
  #[-1,-1,1,1],
  #[-1,-1,-1,1],
  #[1,-1,1,1],
  #[1,-1,-1,1],
  #[1,-1,1,1],
  #[1,-1,-1,1],
  #[1,1,-1,1],
  #[1,1,-1,1],
  #[1,-1,1,1],
  #[1,-1,-1,1],
  #[1,-1,1,1],
  #[1,-1,-1,1],
  #[1,1,-1,1],
  #[1,1,-1,1]]
def signValue4Q2 (i:Fin 24) (k:Fin 4) : ℤ := (signValue4Q2Data[i.val]!).getD k.val 0
theorem signValue4Q2_correct : ∀(i:Fin 24)(k:Fin 4),signValue4Q2 i k=if (∑ l:Fin 4,if (signedTable4 i l).val≤k.val then canonCharge 2 l else 0)=0 then 1 else -1 := by decide +kernel
theorem certWsize4Q2 : signedW4Q2Data.size=23 := by decide +kernel
theorem certGsize4Q2 : signedG4Q2Data.size=24 := by decide +kernel
theorem certGcolsize4Q2 : ∀i:Fin 24,(signedG4Q2Data[i.val]!).size=23 := by decide +kernel
def fastCheck4Q2 (i:Fin 24) : Prop :=
  intGramRow signedW4Q2Data signedG4Q2Data i.val =
    List.ofFn (fun j:Fin 24=>signedD4Q2*neighborMat signFlip4 signValue4Q2 i j)
instance fastCheckDec4Q2 (i:Fin 24) : Decidable (fastCheck4Q2 i) :=
  inferInstanceAs (Decidable (intGramRow signedW4Q2Data signedG4Q2Data i.val =
    List.ofFn (fun j:Fin 24=>signedD4Q2*neighborMat signFlip4 signValue4Q2 i j)))
theorem fastRow4Q2_0 : fastCheck4Q2 0 := by decide +kernel
theorem fastRow4Q2_1 : fastCheck4Q2 1 := by decide +kernel
theorem fastRow4Q2_2 : fastCheck4Q2 2 := by decide +kernel
theorem fastRow4Q2_3 : fastCheck4Q2 3 := by decide +kernel
theorem fastRow4Q2_4 : fastCheck4Q2 4 := by decide +kernel
theorem fastRow4Q2_5 : fastCheck4Q2 5 := by decide +kernel
theorem fastRow4Q2_6 : fastCheck4Q2 6 := by decide +kernel
theorem fastRow4Q2_7 : fastCheck4Q2 7 := by decide +kernel
theorem fastRow4Q2_8 : fastCheck4Q2 8 := by decide +kernel
theorem fastRow4Q2_9 : fastCheck4Q2 9 := by decide +kernel
theorem fastRow4Q2_10 : fastCheck4Q2 10 := by decide +kernel
theorem fastRow4Q2_11 : fastCheck4Q2 11 := by decide +kernel
theorem fastRow4Q2_12 : fastCheck4Q2 12 := by decide +kernel
theorem fastRow4Q2_13 : fastCheck4Q2 13 := by decide +kernel
theorem fastRow4Q2_14 : fastCheck4Q2 14 := by decide +kernel
theorem fastRow4Q2_15 : fastCheck4Q2 15 := by decide +kernel
theorem fastRow4Q2_16 : fastCheck4Q2 16 := by decide +kernel
theorem fastRow4Q2_17 : fastCheck4Q2 17 := by decide +kernel
theorem fastRow4Q2_18 : fastCheck4Q2 18 := by decide +kernel
theorem fastRow4Q2_19 : fastCheck4Q2 19 := by decide +kernel
theorem fastRow4Q2_20 : fastCheck4Q2 20 := by decide +kernel
theorem fastRow4Q2_21 : fastCheck4Q2 21 := by decide +kernel
theorem fastRow4Q2_22 : fastCheck4Q2 22 := by decide +kernel
theorem fastRow4Q2_23 : fastCheck4Q2 23 := by decide +kernel
theorem signedFastPSD4Q2 : (sectorMatrix (canonCharge (n:=4) 2)-1).PosSemidef := by
  apply rowCheck_certificate signedTable4 signedTable4_bijective signedTable4_injective (by decide) 2
    signFlip4 signValue4Q2 signFlip4_correct signValue4Q2_correct
    signedD4Q2 signedD4Q2_pos signedW4Q2Data signedG4Q2Data
    certWsize4Q2 certGsize4Q2 certGcolsize4Q2 signedW4Q2_nonneg
  intro i
  by_cases h0:i.val=0
  · have he : i=0 := Fin.ext h0
    rw [he]
    exact fastRow4Q2_0
  by_cases h1:i.val=1
  · have he : i=1 := Fin.ext h1
    rw [he]
    exact fastRow4Q2_1
  by_cases h2:i.val=2
  · have he : i=2 := Fin.ext h2
    rw [he]
    exact fastRow4Q2_2
  by_cases h3:i.val=3
  · have he : i=3 := Fin.ext h3
    rw [he]
    exact fastRow4Q2_3
  by_cases h4:i.val=4
  · have he : i=4 := Fin.ext h4
    rw [he]
    exact fastRow4Q2_4
  by_cases h5:i.val=5
  · have he : i=5 := Fin.ext h5
    rw [he]
    exact fastRow4Q2_5
  by_cases h6:i.val=6
  · have he : i=6 := Fin.ext h6
    rw [he]
    exact fastRow4Q2_6
  by_cases h7:i.val=7
  · have he : i=7 := Fin.ext h7
    rw [he]
    exact fastRow4Q2_7
  by_cases h8:i.val=8
  · have he : i=8 := Fin.ext h8
    rw [he]
    exact fastRow4Q2_8
  by_cases h9:i.val=9
  · have he : i=9 := Fin.ext h9
    rw [he]
    exact fastRow4Q2_9
  by_cases h10:i.val=10
  · have he : i=10 := Fin.ext h10
    rw [he]
    exact fastRow4Q2_10
  by_cases h11:i.val=11
  · have he : i=11 := Fin.ext h11
    rw [he]
    exact fastRow4Q2_11
  by_cases h12:i.val=12
  · have he : i=12 := Fin.ext h12
    rw [he]
    exact fastRow4Q2_12
  by_cases h13:i.val=13
  · have he : i=13 := Fin.ext h13
    rw [he]
    exact fastRow4Q2_13
  by_cases h14:i.val=14
  · have he : i=14 := Fin.ext h14
    rw [he]
    exact fastRow4Q2_14
  by_cases h15:i.val=15
  · have he : i=15 := Fin.ext h15
    rw [he]
    exact fastRow4Q2_15
  by_cases h16:i.val=16
  · have he : i=16 := Fin.ext h16
    rw [he]
    exact fastRow4Q2_16
  by_cases h17:i.val=17
  · have he : i=17 := Fin.ext h17
    rw [he]
    exact fastRow4Q2_17
  by_cases h18:i.val=18
  · have he : i=18 := Fin.ext h18
    rw [he]
    exact fastRow4Q2_18
  by_cases h19:i.val=19
  · have he : i=19 := Fin.ext h19
    rw [he]
    exact fastRow4Q2_19
  by_cases h20:i.val=20
  · have he : i=20 := Fin.ext h20
    rw [he]
    exact fastRow4Q2_20
  by_cases h21:i.val=21
  · have he : i=21 := Fin.ext h21
    rw [he]
    exact fastRow4Q2_21
  by_cases h22:i.val=22
  · have he : i=22 := Fin.ext h22
    rw [he]
    exact fastRow4Q2_22
  have he : i=23 := Fin.ext (by omega)
  rw [he]
  exact fastRow4Q2_23
#print axioms signedFastPSD4Q2
end Pancake
