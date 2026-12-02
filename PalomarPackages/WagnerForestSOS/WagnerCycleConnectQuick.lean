module
public import WagnerCycleParity
public import Mathlib.Tactic.Tauto
@[expose] public section
namespace Wagner
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem crossing_equiv (C:Finset (Fin 12))(U:Finset (Fin 8))
 (h : ¬∃ i∈C, ((witnessEnds i).1∈U ∧ (witnessEnds i).2∉U) ∨
           ((witnessEnds i).2∈U ∧ (witnessEnds i).1∉U)) (i:Fin 12)(hi:i∈C):
    (witnessEnds i).1∈U ↔ (witnessEnds i).2∈U := by
 have z : ¬(((witnessEnds i).1∈U ∧ (witnessEnds i).2∉U) ∨
           ((witnessEnds i).2∈U ∧ (witnessEnds i).1∉U)) := fun hz => h ⟨i,hi,hz⟩
 tauto


theorem cycle_180 : witnessActualCycle (maskSet 180) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 180) = ({1,2,3,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h2 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 2 (by decide)
 have h4 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 4 (by decide)
 have h5 : (2:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 5 (by decide)
 have h7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 7 (by decide)
 have hr2 : (1:Fin 8)∈U ↔ (2:Fin 8)∈U := (h2).trans h5.symm
 have hr3 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := h2
 have hr7 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := h4
 have hr : (1:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl
   · exact hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl
 · exact hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr7.mp hr

theorem cycle_364 : witnessActualCycle (maskSet 364) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 364) = ({1,2,3,4,5}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h2 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 2 (by decide)
 have h3 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 3 (by decide)
 have h5 : (2:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 5 (by decide)
 have h6 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 6 (by decide)
 have h8 : (4:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 8 (by decide)
 have hr2 : (1:Fin 8)∈U ↔ (2:Fin 8)∈U := (h2).trans h5.symm
 have hr3 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := h2
 have hr4 : (1:Fin 8)∈U ↔ (4:Fin 8)∈U := ((h2).trans h5.symm).trans h6
 have hr5 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := h3
 have hr : (1:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr

theorem cycle_472 : witnessActualCycle (maskSet 472) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 472) = ({1,2,4,5,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h3 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 3 (by decide)
 have h4 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 4 (by decide)
 have h6 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 6 (by decide)
 have h7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 7 (by decide)
 have h8 : (4:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 8 (by decide)
 have hr2 : (1:Fin 8)∈U ↔ (2:Fin 8)∈U := (h4).trans h7.symm
 have hr4 : (1:Fin 8)∈U ↔ (4:Fin 8)∈U := (h3).trans h8.symm
 have hr5 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := h3
 have hr7 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := h4
 have hr : (1:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr2.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr2.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr7.mp hr

theorem cycle_527 : witnessActualCycle (maskSet 527) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 527) = ({0,1,3,5,6}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h0 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 0 (by decide)
 have h1 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 1 (by decide)
 have h2 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 2 (by decide)
 have h3 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 3 (by decide)
 have h9 : (5:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 9 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := (h0).trans h2.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := h0
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := ((h0).trans h2.symm).trans h3
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := h1
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr3.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr3.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr

theorem cycle_699 : witnessActualCycle (maskSet 699) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 699) = ({0,1,2,3,5,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h0 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 0 (by decide)
 have h1 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 1 (by decide)
 have h3 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 3 (by decide)
 have h4 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 4 (by decide)
 have h5 : (2:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 5 (by decide)
 have h7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 7 (by decide)
 have h9 : (5:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 9 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := ((h1).trans h9.symm).trans h3.symm
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := (h0).trans h5.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := h0
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := (h1).trans h9.symm
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := h1
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := ((h0).trans h5.symm).trans h7
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_867 : witnessActualCycle (maskSet 867) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 867) = ({0,2,3,4,5,6}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h0 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 0 (by decide)
 have h1 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 1 (by decide)
 have h5 : (2:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 5 (by decide)
 have h6 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 6 (by decide)
 have h8 : (4:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 8 (by decide)
 have h9 : (5:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 9 (by decide)
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := (h0).trans h5.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := h0
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := ((h0).trans h5.symm).trans h6
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := (((h0).trans h5.symm).trans h6).trans h8
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := h1
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr

theorem cycle_983 : witnessActualCycle (maskSet 983) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 983) = ({0,1,2,3,4,5,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h0 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 0 (by decide)
 have h1 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 1 (by decide)
 have h2 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 2 (by decide)
 have h4 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 4 (by decide)
 have h6 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 6 (by decide)
 have h7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 7 (by decide)
 have h8 : (4:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 8 (by decide)
 have h9 : (5:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 9 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := (h0).trans h2.symm
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := (((h0).trans h2.symm).trans h4).trans h7.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := h0
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := ((((h0).trans h2.symm).trans h4).trans h7.symm).trans h6
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := (h1).trans h9.symm
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := h1
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := ((h0).trans h2.symm).trans h4
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_1047 : witnessActualCycle (maskSet 1047) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 1047) = ({0,1,3,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h0 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 0 (by decide)
 have h1 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 1 (by decide)
 have h2 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 2 (by decide)
 have h4 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 4 (by decide)
 have h10 : (6:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 10 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := (h0).trans h2.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := h0
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := h1
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := ((h0).trans h2.symm).trans h4
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr3.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr3.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_1187 : witnessActualCycle (maskSet 1187) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 1187) = ({0,2,3,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h0 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 0 (by decide)
 have h1 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 1 (by decide)
 have h5 : (2:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 5 (by decide)
 have h7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 7 (by decide)
 have h10 : (6:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 10 (by decide)
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := (h0).trans h5.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := h0
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := h1
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := ((h0).trans h5.symm).trans h7
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_1403 : witnessActualCycle (maskSet 1403) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 1403) = ({0,1,2,3,4,5,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h0 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 0 (by decide)
 have h1 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 1 (by decide)
 have h3 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 3 (by decide)
 have h4 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 4 (by decide)
 have h5 : (2:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 5 (by decide)
 have h6 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 6 (by decide)
 have h8 : (4:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 8 (by decide)
 have h10 : (6:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 10 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := ((((h0).trans h5.symm).trans h6).trans h8).trans h3.symm
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := (h0).trans h5.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := h0
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := ((h0).trans h5.symm).trans h6
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := (((h0).trans h5.symm).trans h6).trans h8
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := h1
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := (h1).trans h10
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_1487 : witnessActualCycle (maskSet 1487) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 1487) = ({0,1,2,3,4,5,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h0 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 0 (by decide)
 have h1 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 1 (by decide)
 have h2 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 2 (by decide)
 have h3 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 3 (by decide)
 have h6 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 6 (by decide)
 have h7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 7 (by decide)
 have h8 : (4:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 8 (by decide)
 have h10 : (6:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 10 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := (h0).trans h2.symm
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := ((((h0).trans h2.symm).trans h3).trans h8.symm).trans h6.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := h0
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := (((h0).trans h2.symm).trans h3).trans h8.symm
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := ((h0).trans h2.symm).trans h3
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := h1
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := (h1).trans h10
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_1560 : witnessActualCycle (maskSet 1560) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 1560) = ({1,5,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h3 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 3 (by decide)
 have h4 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 4 (by decide)
 have h9 : (5:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 9 (by decide)
 have h10 : (6:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 10 (by decide)
 have hr5 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := h3
 have hr6 : (1:Fin 8)∈U ↔ (6:Fin 8)∈U := (h3).trans h9
 have hr7 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := h4
 have hr : (1:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl
   · exact hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl
 · exact hr
 · exact hr5.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_1708 : witnessActualCycle (maskSet 1708) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 1708) = ({1,2,3,5,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h2 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 2 (by decide)
 have h3 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 3 (by decide)
 have h5 : (2:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 5 (by decide)
 have h7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 7 (by decide)
 have h9 : (5:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 9 (by decide)
 have h10 : (6:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 10 (by decide)
 have hr2 : (1:Fin 8)∈U ↔ (2:Fin 8)∈U := (h2).trans h5.symm
 have hr3 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := h2
 have hr5 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := h3
 have hr6 : (1:Fin 8)∈U ↔ (6:Fin 8)∈U := (h3).trans h9
 have hr7 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := ((h2).trans h5.symm).trans h7
 have hr : (1:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_1908 : witnessActualCycle (maskSet 1908) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 1908) = ({1,2,3,4,5,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h2 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 2 (by decide)
 have h4 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 4 (by decide)
 have h5 : (2:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 5 (by decide)
 have h6 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 6 (by decide)
 have h8 : (4:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 8 (by decide)
 have h9 : (5:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 9 (by decide)
 have h10 : (6:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 10 (by decide)
 have hr2 : (1:Fin 8)∈U ↔ (2:Fin 8)∈U := (h2).trans h5.symm
 have hr3 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := h2
 have hr4 : (1:Fin 8)∈U ↔ (4:Fin 8)∈U := ((h2).trans h5.symm).trans h6
 have hr5 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := (((h2).trans h5.symm).trans h6).trans h8
 have hr6 : (1:Fin 8)∈U ↔ (6:Fin 8)∈U := ((((h2).trans h5.symm).trans h6).trans h8).trans h9
 have hr7 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := h4
 have hr : (1:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_1984 : witnessActualCycle (maskSet 1984) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 1984) = ({2,4,5,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h6 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 6 (by decide)
 have h7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 7 (by decide)
 have h8 : (4:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 8 (by decide)
 have h9 : (5:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 9 (by decide)
 have h10 : (6:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 10 (by decide)
 have hr4 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := h6
 have hr5 : (2:Fin 8)∈U ↔ (5:Fin 8)∈U := (h6).trans h8
 have hr6 : (2:Fin 8)∈U ↔ (6:Fin 8)∈U := ((h6).trans h8).trans h9
 have hr7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := h7
 have hr : (2:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_2145 : witnessActualCycle (maskSet 2145) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 2145) = ({0,2,3,4}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h0 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 0 (by decide)
 have h5 : (2:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 5 (by decide)
 have h6 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 6 (by decide)
 have h11 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 11 (by decide)
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := (h0).trans h5.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := h0
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := ((h0).trans h5.symm).trans h6
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl
   · exact hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl
 · exact hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr

theorem cycle_2261 : witnessActualCycle (maskSet 2261) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 2261) = ({0,1,2,3,4,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h0 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 0 (by decide)
 have h2 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 2 (by decide)
 have h4 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 4 (by decide)
 have h6 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 6 (by decide)
 have h7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 7 (by decide)
 have h11 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 11 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := (h0).trans h2.symm
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := (((h0).trans h2.symm).trans h4).trans h7.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := h0
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := h11
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := ((h0).trans h2.symm).trans h4
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr
 · exact hr7.mp hr

theorem cycle_2317 : witnessActualCycle (maskSet 2317) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 2317) = ({0,1,3,4,5}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h0 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 0 (by decide)
 have h2 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 2 (by decide)
 have h3 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 3 (by decide)
 have h8 : (4:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 8 (by decide)
 have h11 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 11 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := (h0).trans h2.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := h0
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := (((h0).trans h2.symm).trans h3).trans h8.symm
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := ((h0).trans h2.symm).trans h3
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr

theorem cycle_2489 : witnessActualCycle (maskSet 2489) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 2489) = ({0,1,2,3,4,5,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h0 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 0 (by decide)
 have h3 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 3 (by decide)
 have h4 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 4 (by decide)
 have h5 : (2:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 5 (by decide)
 have h7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 7 (by decide)
 have h8 : (4:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 8 (by decide)
 have h11 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 11 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := (((h0).trans h5.symm).trans h7).trans h4.symm
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := (h0).trans h5.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := h0
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := h11
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := (h11).trans h8
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := ((h0).trans h5.symm).trans h7
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr7.mp hr

theorem cycle_2670 : witnessActualCycle (maskSet 2670) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 2670) = ({0,1,2,3,4,5,6}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h1 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 1 (by decide)
 have h2 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 2 (by decide)
 have h3 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 3 (by decide)
 have h5 : (2:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 5 (by decide)
 have h6 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 6 (by decide)
 have h9 : (5:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 9 (by decide)
 have h11 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 11 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := ((h1).trans h9.symm).trans h3.symm
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := (h11).trans h6.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := (((h1).trans h9.symm).trans h3.symm).trans h2
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := h11
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := (h1).trans h9.symm
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := h1
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr

theorem cycle_2778 : witnessActualCycle (maskSet 2778) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 2778) = ({0,1,2,4,5,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h1 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 1 (by decide)
 have h3 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 3 (by decide)
 have h4 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 4 (by decide)
 have h6 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 6 (by decide)
 have h7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 7 (by decide)
 have h9 : (5:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 9 (by decide)
 have h11 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 11 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := ((h1).trans h9.symm).trans h3.symm
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := (h11).trans h6.symm
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := h11
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := (h1).trans h9.symm
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := h1
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := (((h1).trans h9.symm).trans h3.symm).trans h4
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr2.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr2.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_2818 : witnessActualCycle (maskSet 2818) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 2818) = ({0,4,5,6}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h1 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 1 (by decide)
 have h8 : (4:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 8 (by decide)
 have h9 : (5:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 9 (by decide)
 have h11 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 11 (by decide)
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := h11
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := (h1).trans h9.symm
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := h1
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl
   · exact hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl
 · exact hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr

theorem cycle_3190 : witnessActualCycle (maskSet 3190) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 3190) = ({0,1,2,3,4,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h1 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 1 (by decide)
 have h2 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 2 (by decide)
 have h4 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 4 (by decide)
 have h5 : (2:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 5 (by decide)
 have h6 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 6 (by decide)
 have h10 : (6:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 10 (by decide)
 have h11 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 11 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := ((h1).trans h10).trans h4.symm
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := (h11).trans h6.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := (((h1).trans h10).trans h4.symm).trans h2
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := h11
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := h1
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := (h1).trans h10
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_3266 : witnessActualCycle (maskSet 3266) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 3266) = ({0,2,4,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h1 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 1 (by decide)
 have h6 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 6 (by decide)
 have h7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 7 (by decide)
 have h10 : (6:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 10 (by decide)
 have h11 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 11 (by decide)
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := (h11).trans h6.symm
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := h11
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := h1
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := (h1).trans h10
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr2.mpr hv
   · exact hr4.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr2.mp hr
 · exact hr4.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_3354 : witnessActualCycle (maskSet 3354) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 3354) = ({0,1,4,5,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h1 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 1 (by decide)
 have h3 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 3 (by decide)
 have h4 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 4 (by decide)
 have h8 : (4:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 8 (by decide)
 have h10 : (6:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 10 (by decide)
 have h11 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 11 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := ((h1).trans h10).trans h4.symm
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := h11
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := (h11).trans h8
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := h1
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := (h1).trans h10
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_3502 : witnessActualCycle (maskSet 3502) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 3502) = ({0,1,2,3,4,5,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h1 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 1 (by decide)
 have h2 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 2 (by decide)
 have h3 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 3 (by decide)
 have h5 : (2:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 5 (by decide)
 have h7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 7 (by decide)
 have h8 : (4:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 8 (by decide)
 have h10 : (6:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 10 (by decide)
 have h11 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 11 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := ((h11).trans h8).trans h3.symm
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := ((h1).trans h10).trans h7.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := (((h1).trans h10).trans h7.symm).trans h5
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := h11
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := (h11).trans h8
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := h1
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := (h1).trans h10
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_3789 : witnessActualCycle (maskSet 3789) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 3789) = ({0,1,2,3,4,5,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h0 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 0 (by decide)
 have h2 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 2 (by decide)
 have h3 : (1:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 3 (by decide)
 have h6 : (2:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 6 (by decide)
 have h7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 7 (by decide)
 have h9 : (5:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 9 (by decide)
 have h10 : (6:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 10 (by decide)
 have h11 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 11 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := (h0).trans h2.symm
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := (h11).trans h6.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := h0
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := h11
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := ((h0).trans h2.symm).trans h3
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := (((h0).trans h2.symm).trans h3).trans h9
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := ((((h0).trans h2.symm).trans h3).trans h9).trans h10
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_3861 : witnessActualCycle (maskSet 3861) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 3861) = ({0,1,3,4,5,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h0 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 0 (by decide)
 have h2 : (1:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 2 (by decide)
 have h4 : (1:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 4 (by decide)
 have h8 : (4:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 8 (by decide)
 have h9 : (5:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 9 (by decide)
 have h10 : (6:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 10 (by decide)
 have h11 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 11 (by decide)
 have hr1 : (0:Fin 8)∈U ↔ (1:Fin 8)∈U := (h0).trans h2.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := h0
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := h11
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := (h11).trans h8
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := (((h0).trans h2.symm).trans h4).trans h10.symm
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := ((h0).trans h2.symm).trans h4
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr1.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr1.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem cycle_4001 : witnessActualCycle (maskSet 4001) := by
 refine ⟨by decide,by decide,?_⟩
 intro U hU hn hneq
 by_contra h
 have hV : witnessSupport (maskSet 4001) = ({0,2,3,4,5,6,7}:Finset (Fin 8)) := by decide
 rw [hV] at hU hneq
 have hsub := Finset.mem_powerset.mp hU
 obtain ⟨v,hv⟩ := hn
 have hvV := hsub hv
 have h0 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 0 (by decide)
 have h5 : (2:Fin 8)∈U ↔ (3:Fin 8)∈U := crossing_equiv _ _ h 5 (by decide)
 have h7 : (2:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 7 (by decide)
 have h8 : (4:Fin 8)∈U ↔ (5:Fin 8)∈U := crossing_equiv _ _ h 8 (by decide)
 have h9 : (5:Fin 8)∈U ↔ (6:Fin 8)∈U := crossing_equiv _ _ h 9 (by decide)
 have h10 : (6:Fin 8)∈U ↔ (7:Fin 8)∈U := crossing_equiv _ _ h 10 (by decide)
 have h11 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := crossing_equiv _ _ h 11 (by decide)
 have hr2 : (0:Fin 8)∈U ↔ (2:Fin 8)∈U := (h0).trans h5.symm
 have hr3 : (0:Fin 8)∈U ↔ (3:Fin 8)∈U := h0
 have hr4 : (0:Fin 8)∈U ↔ (4:Fin 8)∈U := h11
 have hr5 : (0:Fin 8)∈U ↔ (5:Fin 8)∈U := (h11).trans h8
 have hr6 : (0:Fin 8)∈U ↔ (6:Fin 8)∈U := (((h0).trans h5.symm).trans h7).trans h10.symm
 have hr7 : (0:Fin 8)∈U ↔ (7:Fin 8)∈U := ((h0).trans h5.symm).trans h7
 have hr : (0:Fin 8)∈U := by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hvV
   rcases hvV with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact hv
   · exact hr2.mpr hv
   · exact hr3.mpr hv
   · exact hr4.mpr hv
   · exact hr5.mpr hv
   · exact hr6.mpr hv
   · exact hr7.mpr hv
 apply hneq (Finset.Subset.antisymm hsub ?_)
 intro w hw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact hr
 · exact hr2.mp hr
 · exact hr3.mp hr
 · exact hr4.mp hr
 · exact hr5.mp hr
 · exact hr6.mp hr
 · exact hr7.mp hr

theorem nocycle_0 : ¬witnessActualCycle (maskSet 0) := by
 intro h; exact (by decide : ¬(maskSet 0).Nonempty) h.1

theorem nocycle_2998 : ¬witnessActualCycle (maskSet 2998) := by
 intro h
 exact (by decide : ¬∃ i∈maskSet 2998, ((witnessEnds i).1∈({0,4,5,6}:Finset (Fin 8)) ∧ (witnessEnds i).2∉({0,4,5,6}:Finset (Fin 8))) ∨
   ((witnessEnds i).2∈({0,4,5,6}:Finset (Fin 8)) ∧ (witnessEnds i).1∉({0,4,5,6}:Finset (Fin 8)))) (h.2.2 {0,4,5,6} (by decide) (by decide) (by decide))

theorem nocycle_3705 : ¬witnessActualCycle (maskSet 3705) := by
 intro h
 exact (by decide : ¬∃ i∈maskSet 3705, ((witnessEnds i).1∈({0,2,3,4}:Finset (Fin 8)) ∧ (witnessEnds i).2∉({0,2,3,4}:Finset (Fin 8))) ∨
   ((witnessEnds i).2∈({0,2,3,4}:Finset (Fin 8)) ∧ (witnessEnds i).1∉({0,2,3,4}:Finset (Fin 8)))) (h.2.2 {0,2,3,4} (by decide) (by decide) (by decide))

theorem mask_cycle_exact (m:ℕ) (hm:m∈evenMasks) :
    m∈witnessCycleMasks ↔ witnessActualCycle (maskSet m) := by
 simp only [evenMasks,List.mem_cons,List.mem_nil_iff,or_false] at hm
 rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact ⟨fun h=>False.elim ((by decide : 0∉witnessCycleMasks) h),fun h=>False.elim (nocycle_0 h)⟩
 · exact ⟨fun _=>cycle_180,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_364,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_472,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_527,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_699,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_867,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_983,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_1047,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_1187,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_1403,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_1487,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_1560,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_1708,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_1908,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_1984,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_2145,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_2261,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_2317,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_2489,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_2670,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_2778,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_2818,fun _=>by decide⟩
 · exact ⟨fun h=>False.elim ((by decide : 2998∉witnessCycleMasks) h),fun h=>False.elim (nocycle_2998 h)⟩
 · exact ⟨fun _=>cycle_3190,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_3266,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_3354,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_3502,fun _=>by decide⟩
 · exact ⟨fun h=>False.elim ((by decide : 3705∉witnessCycleMasks) h),fun h=>False.elim (nocycle_3705 h)⟩
 · exact ⟨fun _=>cycle_3789,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_3861,fun _=>by decide⟩
 · exact ⟨fun _=>cycle_4001,fun _=>by decide⟩

theorem witness_cycles_exact (C:Finset (Fin 12)) : C∈witnessCycles ↔ witnessActualCycle C := by
 constructor
 · intro hc
   obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hc
   have hm' : m∈witnessCycleMasks := List.mem_toFinset.mp hm
   have hme:m∈evenMasks := by
     simp only [witnessCycleMasks,List.mem_cons,List.mem_nil_iff,or_false] at hm'
     rcases hm' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
   exact (mask_cycle_exact m hme).mp hm'
 · intro hc
   obtain ⟨m,hm,rfl⟩ := even_mask_complete C hc.2.1
   exact Finset.mem_image.mpr ⟨m,List.mem_toFinset.mpr ((mask_cycle_exact m hm).mpr hc),rfl⟩

#print axioms witness_cycles_exact
end Wagner
