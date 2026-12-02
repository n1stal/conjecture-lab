module
public import CertChecks
@[expose] public section
namespace BoninTutte
open Finset Matroid
noncomputable section
set_option maxHeartbeats 0

def M0 : Matroid E := familyMatroid _ p0_nonempty exchange0
def M1 : Matroid E := familyMatroid _ p1_nonempty exchange1

theorem matroid0_path : isPathMatroid P0 Q0 M0 := by
  refine ⟨family_ground ..,?_⟩
  intro B
  exact (family_base _ _ _ B).trans (mem_baseFamily _ _ p0_card B)

theorem matroid1_path : isPathMatroid P1 Q1 M1 := by
  refine ⟨family_ground ..,?_⟩
  intro B
  exact (family_base _ _ _ B).trans (mem_baseFamily _ _ p1_card B)

theorem cut_bound (A B Z:Finset E) (r:ℕ) (h : (A∩Z).card ≤ r) : (B∩A).card ≤ r+(B \ Z).card := by
  have h1:((B∩A)∩Z).card≤(A∩Z).card:=card_le_card (by intro x hx; exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).2,(mem_inter.mp hx).2⟩)
  have h2:((B∩A) \ Z).card≤(B \ Z).card:=card_le_card (sdiff_subset_sdiff_left Z inter_subset_left)
  have he:=card_sdiff_add_card_inter (B∩A) Z
  omega

theorem rank0_exact (B:Finset E) : (M0.eRk (B:Set E)).toNat=fastRank0 B := by
  rw [M0,family_rank]
  apply le_antisymm
  · apply Finset.sup_le
    intro A hA
    unfold fastRank0
    repeat' apply le_min
    · exact card_le_card inter_subset_left
    · exact cut_bound A B {0,1,2,3} 2 (cut0 A hA ({0,1,2,3},2) (by decide))
    · exact cut_bound A B {8,9} 1 (cut0 A hA ({8,9},1) (by decide))
    · exact cut_bound A B {0,1,2,3,8,9} 3 (cut0 A hA ({0,1,2,3,8,9},3) (by decide))
    · exact cut_bound A B {3,4,5,6,7,8,9} 3 (cut0 A hA ({3,4,5,6,7,8,9},3) (by decide))
    · exact cut_bound A B {0,1,2,3,4,5,6,7,8,9} 4 (cut0 A hA ({0,1,2,3,4,5,6,7,8,9},4) (by decide))
  · rw [←(witness0_ok B).2]
    exact Finset.le_sup (f:=fun A=>(B∩A).card) ((mem_baseFamily _ _ p0_card _).mpr (witness0_ok B).1)

theorem rank1_exact (B:Finset E) : (M1.eRk (B:Set E)).toNat=fastRank1 B := by
  rw [M1,family_rank]
  apply le_antisymm
  · apply Finset.sup_le
    intro A hA
    unfold fastRank1
    repeat' apply le_min
    · exact card_le_card inter_subset_left
    · exact cut_bound A B {0,1,2} 2 (cut1 A hA ({0,1,2},2) (by decide))
    · exact cut_bound A B {3,4,5} 2 (cut1 A hA ({3,4,5},2) (by decide))
    · exact cut_bound A B {0,1,2,3,4,5} 3 (cut1 A hA ({0,1,2,3,4,5},3) (by decide))
    · exact cut_bound A B {8,9} 1 (cut1 A hA ({8,9},1) (by decide))
    · exact cut_bound A B {0,1,2,8,9} 3 (cut1 A hA ({0,1,2,8,9},3) (by decide))
    · exact cut_bound A B {6,7,8,9} 2 (cut1 A hA ({6,7,8,9},2) (by decide))
    · exact cut_bound A B {3,4,5,6,7,8,9} 3 (cut1 A hA ({3,4,5,6,7,8,9},3) (by decide))
    · exact cut_bound A B {0,1,2,3,4,5,6,7,8,9} 4 (cut1 A hA ({0,1,2,3,4,5,6,7,8,9},4) (by decide))
  · rw [←(witness1_ok B).2]
    exact Finset.le_sup (f:=fun A=>(B∩A).card) ((mem_baseFamily _ _ p1_card _).mpr (witness1_ok B).1)

def switchEquiv : Finset E ≃ Finset E :=
  ⟨switch,switchBack,fun B=>(switch_ok B).2.2,switch_back_ok⟩

theorem rank_count_eq (a r:ℕ) : rankCount M0 a r=rankCount M1 a r := by
  classical
  unfold rankCount
  apply Finset.card_bij (fun B _=>switch B)
  · intro B hB
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hB ⊢
    rw [rank1_exact, (switch_ok B).1,(switch_ok B).2.1,←rank0_exact]
    exact hB
  · intro B _ C _ he
    exact switchEquiv.injective he
  · intro C hC
    refine ⟨switchBack C,?_,switch_back_ok C⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hC ⊢
    have hs:=switch_ok (switchBack C)
    rw [switch_back_ok] at hs
    rw [rank1_exact] at hC
    rw [rank0_exact,←hs.1,←hs.2.1]
    exact hC

#print axioms rank_count_eq
end
end BoninTutte
