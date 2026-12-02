module
public import WagnerMask
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
namespace Wagner
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Finset
def bit (C:Finset (Fin 12)) (i:Fin 12) : ℕ := if i∈C then 1 else 0

theorem witness_deg_sum (C:Finset (Fin 12)) (v:Fin 8) :
 witnessDeg C v = ∑ i:Fin 12, if (witnessEnds i).1=v ∨ (witnessEnds i).2=v then bit C i else 0 := by
  rw [witnessDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ C)]
  rotate_left
  · intro i _ hi
    simp [bit,hi]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [bit,hi]

theorem deg0 (C:Finset (Fin 12)) :
 witnessDeg C 0=bit C 0 + bit C 1 + bit C 11 := by
 rw [witness_deg_sum]
 simp [Fin.sum_univ_succ,witnessEnds]
 omega
theorem deg1 (C:Finset (Fin 12)) :
 witnessDeg C 1=bit C 2+bit C 3+bit C 4 := by
 rw [witness_deg_sum]
 simp [Fin.sum_univ_succ,witnessEnds]
 omega

theorem deg2 (C:Finset (Fin 12)) :
 witnessDeg C 2=bit C 5+bit C 6+bit C 7 := by
 rw [witness_deg_sum]
 simp [Fin.sum_univ_succ,witnessEnds]
 omega

theorem deg3 (C:Finset (Fin 12)) :
 witnessDeg C 3=bit C 0+bit C 2+bit C 5 := by
 rw [witness_deg_sum]
 simp [Fin.sum_univ_succ,witnessEnds]
 omega

theorem deg4 (C:Finset (Fin 12)) :
 witnessDeg C 4=bit C 6+bit C 8+bit C 11 := by
 rw [witness_deg_sum]
 simp [Fin.sum_univ_succ,witnessEnds]
 omega

theorem deg5 (C:Finset (Fin 12)) :
 witnessDeg C 5=bit C 3+bit C 8+bit C 9 := by
 rw [witness_deg_sum]
 simp [Fin.sum_univ_succ,witnessEnds]
 omega

theorem deg6 (C:Finset (Fin 12)) :
 witnessDeg C 6=bit C 1+bit C 9+bit C 10 := by
 rw [witness_deg_sum]
 simp [Fin.sum_univ_succ,witnessEnds]
 omega

theorem deg7 (C:Finset (Fin 12)) :
 witnessDeg C 7=bit C 4+bit C 7+bit C 10 := by
 rw [witness_deg_sum]
 simp [Fin.sum_univ_succ,witnessEnds]
 omega


def EvenDegrees (C:Finset (Fin 12)) := ∀v:Fin 8, witnessDeg C v=0 ∨ witnessDeg C v=2
instance evenDegreesDec : DecidablePred EvenDegrees := fun _ => inferInstanceAs (Decidable (∀_v:Fin 8, _ ∨ _))

theorem bit_le_one (C:Finset (Fin 12)) (i:Fin 12):bit C i≤1 := by
 unfold bit; split <;> decide

theorem bit_eq_iff (C D:Finset (Fin 12)) (i:Fin 12) : bit C i=bit D i ↔ (i∈C ↔ i∈D) := by
 unfold bit; by_cases hc:i∈C <;> by_cases hd:i∈D <;> simp [hc,hd]

theorem even_unique (C D:Finset (Fin 12)) (hc:EvenDegrees C)(hd:EvenDegrees D)
 (h7:bit C 7=bit D 7)(h8:bit C 8=bit D 8)(h9:bit C 9=bit D 9)
 (h10:bit C 10=bit D 10)(h11:bit C 11=bit D 11) : C=D := by
 have bc0 := bit_le_one C 0
 have bd0 := bit_le_one D 0
 have bc1 := bit_le_one C 1
 have bd1 := bit_le_one D 1
 have bc2 := bit_le_one C 2
 have bd2 := bit_le_one D 2
 have bc3 := bit_le_one C 3
 have bd3 := bit_le_one D 3
 have bc4 := bit_le_one C 4
 have bd4 := bit_le_one D 4
 have bc5 := bit_le_one C 5
 have bd5 := bit_le_one D 5
 have bc6 := bit_le_one C 6
 have bd6 := bit_le_one D 6
 have bc7 := bit_le_one C 7
 have bd7 := bit_le_one D 7
 have bc8 := bit_le_one C 8
 have bd8 := bit_le_one D 8
 have bc9 := bit_le_one C 9
 have bd9 := bit_le_one D 9
 have bc10 := bit_le_one C 10
 have bd10 := bit_le_one D 10
 have bc11 := bit_le_one C 11
 have bd11 := bit_le_one D 11
 have hc4 := hc 4
 have hd4 := hd 4
 rw [deg4] at hc4 hd4
 have h6:bit C 6=bit D 6 := by omega
 have hc2 := hc 2
 have hd2 := hd 2
 rw [deg2] at hc2 hd2
 have h5:bit C 5=bit D 5 := by omega
 have hc5 := hc 5
 have hd5 := hd 5
 rw [deg5] at hc5 hd5
 have h3:bit C 3=bit D 3 := by omega
 have hc6 := hc 6
 have hd6 := hd 6
 rw [deg6] at hc6 hd6
 have h1:bit C 1=bit D 1 := by omega
 have hc7 := hc 7
 have hd7 := hd 7
 rw [deg7] at hc7 hd7
 have h4:bit C 4=bit D 4 := by omega
 have hc1 := hc 1
 have hd1 := hd 1
 rw [deg1] at hc1 hd1
 have h2:bit C 2=bit D 2 := by omega
 have hc0 := hc 0
 have hd0 := hd 0
 rw [deg0] at hc0 hd0
 have h0:bit C 0=bit D 0 := by omega

 ext i
 apply (bit_eq_iff C D i).mp
 have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11 := by
   have := i.isLt
   omega
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

def evenMasks : List ℕ := [0,180,364,472,527,699,867,983,1047,1187,1403,1487,1560,1708,1908,1984,2145,2261,2317,2489,2670,2778,2818,2998,3190,3266,3354,3502,3705,3789,3861,4001]

theorem even_mask_exists : ∀b7 b8 b9 b10 b11:Bool, ∃m:Fin 4096,
 m.val∈evenMasks ∧ EvenDegrees (maskSet m.val) ∧
 m.val.testBit 7=b7 ∧ m.val.testBit 8=b8 ∧ m.val.testBit 9=b9 ∧ m.val.testBit 10=b10 ∧ m.val.testBit 11=b11 := by
 intro b7 b8 b9 b10 b11
 cases b7 <;> cases b8 <;> cases b9 <;> cases b10 <;> cases b11
 · exact ⟨0,by decide⟩
 · exact ⟨2145,by decide⟩
 · exact ⟨1047,by decide⟩
 · exact ⟨3190,by decide⟩
 · exact ⟨527,by decide⟩
 · exact ⟨2670,by decide⟩
 · exact ⟨1560,by decide⟩
 · exact ⟨3705,by decide⟩
 · exact ⟨364,by decide⟩
 · exact ⟨2317,by decide⟩
 · exact ⟨1403,by decide⟩
 · exact ⟨3354,by decide⟩
 · exact ⟨867,by decide⟩
 · exact ⟨2818,by decide⟩
 · exact ⟨1908,by decide⟩
 · exact ⟨3861,by decide⟩
 · exact ⟨180,by decide⟩
 · exact ⟨2261,by decide⟩
 · exact ⟨1187,by decide⟩
 · exact ⟨3266,by decide⟩
 · exact ⟨699,by decide⟩
 · exact ⟨2778,by decide⟩
 · exact ⟨1708,by decide⟩
 · exact ⟨3789,by decide⟩
 · exact ⟨472,by decide⟩
 · exact ⟨2489,by decide⟩
 · exact ⟨1487,by decide⟩
 · exact ⟨3502,by decide⟩
 · exact ⟨983,by decide⟩
 · exact ⟨2998,by decide⟩
 · exact ⟨1984,by decide⟩
 · exact ⟨4001,by decide⟩

theorem even_mask_complete (C:Finset (Fin 12)) (hc:EvenDegrees C) : ∃m∈evenMasks,maskSet m=C := by
 obtain ⟨m,hm,hD,h7,h8,h9,h10,h11⟩ := even_mask_exists (decide ((7:Fin 12)∈C)) (decide ((8:Fin 12)∈C)) (decide ((9:Fin 12)∈C)) (decide ((10:Fin 12)∈C)) (decide ((11:Fin 12)∈C))
 refine ⟨m.val,hm,even_unique _ _ hD hc ?_ ?_ ?_ ?_ ?_⟩
 · apply (bit_eq_iff _ _ _).mpr
   rw [maskSet_mem]
   change m.val.testBit 7 = true ↔ (7:Fin 12)∈C
   rw [h7]
   simp
 · apply (bit_eq_iff _ _ _).mpr
   rw [maskSet_mem]
   change m.val.testBit 8 = true ↔ (8:Fin 12)∈C
   rw [h8]
   simp
 · apply (bit_eq_iff _ _ _).mpr
   rw [maskSet_mem]
   change m.val.testBit 9 = true ↔ (9:Fin 12)∈C
   rw [h9]
   simp
 · apply (bit_eq_iff _ _ _).mpr
   rw [maskSet_mem]
   change m.val.testBit 10 = true ↔ (10:Fin 12)∈C
   rw [h10]
   simp
 · apply (bit_eq_iff _ _ _).mpr
   rw [maskSet_mem]
   change m.val.testBit 11 = true ↔ (11:Fin 12)∈C
   rw [h11]
   simp

end Wagner
