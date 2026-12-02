module
public import Blocks0
public import Blocks1
public import Blocks2
public import Blocks3
@[expose] public section
namespace BoninTutte
open Finset
theorem all_blockCert : ∀ B:Finset E,blockCert B := by
  apply split_all
  intro A hA C hC
  have hcases:=low_cases_sub ⟨A,hA⟩
  dsimp at hcases
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block0 ⟨C,hC⟩
  · exact block1 ⟨C,hC⟩
  · exact block2 ⟨C,hC⟩
  · exact block3 ⟨C,hC⟩
  · exact block4 ⟨C,hC⟩
  · exact block5 ⟨C,hC⟩
  · exact block6 ⟨C,hC⟩
  · exact block7 ⟨C,hC⟩
  · exact block8 ⟨C,hC⟩
  · exact block9 ⟨C,hC⟩
  · exact block10 ⟨C,hC⟩
  · exact block11 ⟨C,hC⟩
  · exact block12 ⟨C,hC⟩
  · exact block13 ⟨C,hC⟩
  · exact block14 ⟨C,hC⟩
  · exact block15 ⟨C,hC⟩
  · exact block16 ⟨C,hC⟩
  · exact block17 ⟨C,hC⟩
  · exact block18 ⟨C,hC⟩
  · exact block19 ⟨C,hC⟩
  · exact block20 ⟨C,hC⟩
  · exact block21 ⟨C,hC⟩
  · exact block22 ⟨C,hC⟩
  · exact block23 ⟨C,hC⟩
  · exact block24 ⟨C,hC⟩
  · exact block25 ⟨C,hC⟩
  · exact block26 ⟨C,hC⟩
  · exact block27 ⟨C,hC⟩
  · exact block28 ⟨C,hC⟩
  · exact block29 ⟨C,hC⟩
  · exact block30 ⟨C,hC⟩
  · exact block31 ⟨C,hC⟩
theorem cut0 : ∀A∈baseFamily P0 Q0,∀ z∈cuts0,(A∩z.1).card≤z.2 := fun A hA z hz=>(all_blockCert A).1 ((mem_baseFamily _ _ p0_card _).mp hA) ⟨z,hz⟩
theorem cut1 : ∀A∈baseFamily P1 Q1,∀ z∈cuts1,(A∩z.1).card≤z.2 := fun A hA z hz=>(all_blockCert A).2.1 ((mem_baseFamily _ _ p1_card _).mp hA) ⟨z,hz⟩
theorem witness0_ok : ∀B:Finset E, pathBase P0 Q0 (witness0 B) ∧ (B∩witness0 B).card=fastRank0 B := fun B=>(all_blockCert B).2.2.1
theorem witness1_ok : ∀B:Finset E, pathBase P1 Q1 (witness1 B) ∧ (B∩witness1 B).card=fastRank1 B := fun B=>(all_blockCert B).2.2.2.1
theorem switch_ok : ∀B:Finset E, (switch B).card=B.card ∧ fastRank1 (switch B)=fastRank0 B ∧ switchBack (switch B)=B := fun B=>(all_blockCert B).2.2.2.2.1
theorem switch_back_ok : ∀B:Finset E, switch (switchBack B)=B := fun B=>(all_blockCert B).2.2.2.2.2.1
theorem certNo0 : ∀B:Finset E,¬certSimpleFlat fastRank0 B := fun B=>(all_blockCert B).2.2.2.2.2.2
theorem certYes1 : certSimpleFlat fastRank1 {0,1,2} := by decide
end BoninTutte
