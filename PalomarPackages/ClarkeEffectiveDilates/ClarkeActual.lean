module
public import ClarkeCounts
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
noncomputable section

def coordSwap (z:Fin 7→ℤ):Fin 7→ℤ :=
  ![z 3,z 4,z 5,z 0,z 1,z 2,z 6]

def raySwap : Fin 8→Fin 8 := ![1,0,3,2,5,4,7,6]

theorem raySwap_eq (i:Fin 8)(j:Fin 7) :
    coordSwap (rays ℤ i) j = rays ℤ (raySwap i) j := by
  fin_cases i <;> fin_cases j <;> decide

theorem fixedEmbed_cast (z:Fin 4→ℤ) :
    fixedEmbed (fun j=>(z j:ℝ))=fun j=>((fixedEmbed (R:=ℤ) z j:ℤ):ℝ) := by
  funext j
  fin_cases j <;> rfl

def extractFixed (z:Fin 7→ℤ):Fin 4→ℤ := ![z 0,z 1,z 2,z 6]

theorem fixedExtract_roundtrip (z:Fin 7→ℤ)
    (h0:z 0=z 3)(h1:z 1=z 4)(h2:z 2=z 5):
    fixedEmbed (extractFixed z)=z := by
  funext j
  fin_cases j <;> simp [fixedEmbed,extractFixed,h0,h1,h2]

theorem extractFixed_roundtrip (z:Fin 4→ℤ):
    extractFixed (fixedEmbed z)=z := by
  funext j
  fin_cases j <;> rfl

theorem fixedEmbed_mem (z:fixedLatticeCone) :
    cone (fun j=>((fixedEmbed (R:=ℤ) z.val j:ℤ):ℝ)) := by
  rw [←fixedEmbed_cast,actual_fixedCone]
  exact z.property

theorem extractFixed_mem (z:latticeCone)
    (h0:z.val 0=z.val 3)(h1:z.val 1=z.val 4)(h2:z.val 2=z.val 5):
    fixedCone (fun j=>(extractFixed z.val j:ℝ)) := by
  rw [←actual_fixedCone,fixedEmbed_cast,fixedExtract_roundtrip _ h0 h1 h2]
  exact z.property

def actualFixedEquiv (k:ℕ):
    {z:fixedLatticeCone // z.val 3=(k:ℤ)} ≃
    {z:latticeCone // z.val 6=(k:ℤ) ∧ z.val 0=z.val 3 ∧ z.val 1=z.val 4 ∧ z.val 2=z.val 5} where
  toFun z := ⟨⟨fixedEmbed z.val.val,fixedEmbed_mem z.val⟩,by
    exact ⟨z.property,rfl,rfl,rfl⟩⟩
  invFun z := ⟨⟨extractFixed z.val.val,
      extractFixed_mem z.val z.property.2.1 z.property.2.2.1 z.property.2.2.2⟩,z.property.1⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact extractFixed_roundtrip z.val.val
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact fixedExtract_roundtrip z.val.val z.property.2.1 z.property.2.2.1 z.property.2.2.2

theorem actualFixedCount_eq (k:ℕ):actualFixedCount k=fixedCount k :=
  (Nat.card_congr (actualFixedEquiv k)).symm

end
end ClarkeDilates
