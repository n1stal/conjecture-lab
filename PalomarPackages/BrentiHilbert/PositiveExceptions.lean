module
public import WeightCert
public import TwoStep
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
open Finset Polynomial
namespace BrentiHilbert
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem initialNeg_weight_range {m:ℕ} (u:Fin m→ℕ) :
    (∑ z:Σ i:Fin m,Fin (u i),initialNeg u z) =
      ∑ i:Fin m,∑ j∈range (u i),(m-j) := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  exact Fin.sum_univ_eq_sum_range (fun j:ℕ=>m-j) (u i)


def vec_5_2:Fin 14→ℕ := ![1,1,1,1,2,2,2,2,2,2,2,2,2,2]
theorem poly_5_2 : weightFuel 7 ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1)} : Finset (ℕ×ℕ)) (fun d _=>B 7 (-(d:ℤ)))=descentPoly 7 vec_5_2 := by
  rw [wt_5_2]
  unfold descentPoly
  simp [vec_5_2,Fin.sum_univ_succ] <;> ring
theorem hilbert_5_2 : MacaulayAt 7 (weightFuel 7 ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1)} : Finset (ℕ×ℕ)) (fun d _=>B 7 (-(d:ℤ)))) := by
  rw [←hilbertAt_iff_macaulay,poly_5_2]
  have hn : Fintype.card (Σ i:Fin 14,Fin (vec_5_2 i))=24 := by
    rw [initial_card]
    norm_num [vec_5_2,Fin.sum_univ_succ]
  have hs : (∑ z:Σ i:Fin 14,Fin (vec_5_2 i),initialNeg vec_5_2 z)=326 := by
    rw [initialNeg_weight_range]
    norm_num [vec_5_2,Fin.sum_univ_succ,Finset.sum_range_succ]
  have ht : Fintype.card (Tri 14)=91 := by have h:=tri_card 14;omega
  have hw : (∑ z:Tri 14,initialPos 14 z)=910 := by
    have h:=tri_weight 14
    change 3*(∑ z:Tri 14,initialPos 14 z)=14*(14-1)*(14+1) at h
    omega
  have ht1 : Fintype.card (Tri 67)=2211 := by have h:=tri_card 67;omega
  have hw1 : (∑ z:Tri 67,(67-z.2.val))=100232 := by have h:=tri_weight 67;omega
  have hm1 : Fintype.card (Tri (14+1))=105 := by have h:=tri_card (14+1);omega
  apply two_step_hilbert 5 vec_5_2
  · decide
  all_goals norm_num [hn,hs,ht,hw,ht1,hw1,hm1]
  change 2520 ≤ ∑ z:Tri 67,(67-z.2.val)
  rw [hw1]
  decide

def vec_5_1_1:Fin 15→ℕ := ![2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
theorem poly_5_1_1 : weightFuel 7 ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0)} : Finset (ℕ×ℕ)) (fun d _=>B 7 (-(d:ℤ)))=descentPoly 7 vec_5_1_1 := by
  rw [wt_5_1_1]
  unfold descentPoly
  simp [vec_5_1_1,Fin.sum_univ_succ] <;> ring
theorem hilbert_5_1_1 : MacaulayAt 7 (weightFuel 7 ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0)} : Finset (ℕ×ℕ)) (fun d _=>B 7 (-(d:ℤ)))) := by
  rw [←hilbertAt_iff_macaulay,poly_5_1_1]
  have hn : Fintype.card (Σ i:Fin 15,Fin (vec_5_1_1 i))=30 := by
    rw [initial_card]
    norm_num [vec_5_1_1,Fin.sum_univ_succ]
  have hs : (∑ z:Σ i:Fin 15,Fin (vec_5_1_1 i),initialNeg vec_5_1_1 z)=435 := by
    rw [initialNeg_weight_range]
    norm_num [vec_5_1_1,Fin.sum_univ_succ,Finset.sum_range_succ]
  have ht : Fintype.card (Tri 15)=105 := by have h:=tri_card 15;omega
  have hw : (∑ z:Tri 15,initialPos 15 z)=1120 := by
    have h:=tri_weight 15
    change 3*(∑ z:Tri 15,initialPos 15 z)=15*(15-1)*(15+1) at h
    omega
  have ht1 : Fintype.card (Tri 75)=2775 := by have h:=tri_card 75;omega
  have hw1 : (∑ z:Tri 75,(75-z.2.val))=140600 := by have h:=tri_weight 75;omega
  have hm1 : Fintype.card (Tri (15+1))=120 := by have h:=tri_card (15+1);omega
  apply two_step_hilbert 5 vec_5_1_1
  · decide
  all_goals norm_num [hn,hs,ht,hw,ht1,hw1,hm1]
  change 3600 ≤ ∑ z:Tri 75,(75-z.2.val)
  rw [hw1]
  decide

def vec_4_3:Fin 14→ℕ := ![1,1,2,2,2,2,2,2,2,2,3,3,3,3]
theorem poly_4_3 : weightFuel 7 ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)) (fun d _=>B 7 (-(d:ℤ)))=descentPoly 7 vec_4_3 := by
  rw [wt_4_3]
  unfold descentPoly
  simp [vec_4_3,Fin.sum_univ_succ] <;> ring
theorem hilbert_4_3 : MacaulayAt 7 (weightFuel 7 ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)) (fun d _=>B 7 (-(d:ℤ)))) := by
  rw [←hilbertAt_iff_macaulay,poly_4_3]
  have hn : Fintype.card (Σ i:Fin 14,Fin (vec_4_3 i))=30 := by
    rw [initial_card]
    norm_num [vec_4_3,Fin.sum_univ_succ]
  have hs : (∑ z:Σ i:Fin 14,Fin (vec_4_3 i),initialNeg vec_4_3 z)=400 := by
    rw [initialNeg_weight_range]
    norm_num [vec_4_3,Fin.sum_univ_succ,Finset.sum_range_succ]
  have ht : Fintype.card (Tri 14)=91 := by have h:=tri_card 14;omega
  have hw : (∑ z:Tri 14,initialPos 14 z)=910 := by
    have h:=tri_weight 14
    change 3*(∑ z:Tri 14,initialPos 14 z)=14*(14-1)*(14+1) at h
    omega
  have ht1 : Fintype.card (Tri 61)=1830 := by have h:=tri_card 61;omega
  have hw1 : (∑ z:Tri 61,(61-z.2.val))=75640 := by have h:=tri_weight 61;omega
  have hm1 : Fintype.card (Tri (14+1))=105 := by have h:=tri_card (14+1);omega
  apply two_step_hilbert 5 vec_4_3
  · decide
  all_goals norm_num [hn,hs,ht,hw,ht1,hw1,hm1]
  change 3150 ≤ ∑ z:Tri 61,(61-z.2.val)
  rw [hw1]
  decide

def vec_3_1_1_1_1:Fin 15→ℕ := ![4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]
theorem poly_3_1_1_1_1 : weightFuel 7 ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) (fun d _=>B 7 (-(d:ℤ)))=descentPoly 7 vec_3_1_1_1_1 := by
  rw [wt_3_1_1_1_1]
  unfold descentPoly
  simp [vec_3_1_1_1_1,Fin.sum_univ_succ] <;> ring
theorem hilbert_3_1_1_1_1 : MacaulayAt 7 (weightFuel 7 ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) (fun d _=>B 7 (-(d:ℤ)))) := by
  rw [←hilbertAt_iff_macaulay,poly_3_1_1_1_1]
  have hn : Fintype.card (Σ i:Fin 15,Fin (vec_3_1_1_1_1 i))=60 := by
    rw [initial_card]
    norm_num [vec_3_1_1_1_1,Fin.sum_univ_succ]
  have hs : (∑ z:Σ i:Fin 15,Fin (vec_3_1_1_1_1 i),initialNeg vec_3_1_1_1_1 z)=810 := by
    rw [initialNeg_weight_range]
    norm_num [vec_3_1_1_1_1,Fin.sum_univ_succ,Finset.sum_range_succ]
  have ht : Fintype.card (Tri 15)=105 := by have h:=tri_card 15;omega
  have hw : (∑ z:Tri 15,initialPos 15 z)=1120 := by
    have h:=tri_weight 15
    change 3*(∑ z:Tri 15,initialPos 15 z)=15*(15-1)*(15+1) at h
    omega
  have ht1 : Fintype.card (Tri 45)=990 := by have h:=tri_card 45;omega
  have hw1 : (∑ z:Tri 45,(45-z.2.val))=30360 := by have h:=tri_weight 45;omega
  have hm1 : Fintype.card (Tri (15+1))=120 := by have h:=tri_card (15+1);omega
  apply two_step_hilbert 5 vec_3_1_1_1_1
  · decide
  all_goals norm_num [hn,hs,ht,hw,ht1,hw1,hm1]
  change 7200 ≤ ∑ z:Tri 45,(45-z.2.val)
  rw [hw1]
  decide

def vec_2_2_2_1:Fin 14→ℕ := ![3,3,3,3,4,4,4,4,4,4,4,4,5,5]
theorem poly_2_2_2_1 : weightFuel 7 ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)) (fun d _=>B 7 (-(d:ℤ)))=descentPoly 7 vec_2_2_2_1 := by
  rw [wt_2_2_2_1]
  unfold descentPoly
  simp [vec_2_2_2_1,Fin.sum_univ_succ] <;> ring
theorem hilbert_2_2_2_1 : MacaulayAt 7 (weightFuel 7 ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)) (fun d _=>B 7 (-(d:ℤ)))) := by
  rw [←hilbertAt_iff_macaulay,poly_2_2_2_1]
  have hn : Fintype.card (Σ i:Fin 14,Fin (vec_2_2_2_1 i))=54 := by
    rw [initial_card]
    norm_num [vec_2_2_2_1,Fin.sum_univ_succ]
  have hs : (∑ z:Σ i:Fin 14,Fin (vec_2_2_2_1 i),initialNeg vec_2_2_2_1 z)=676 := by
    rw [initialNeg_weight_range]
    norm_num [vec_2_2_2_1,Fin.sum_univ_succ,Finset.sum_range_succ]
  have ht : Fintype.card (Tri 14)=91 := by have h:=tri_card 14;omega
  have hw : (∑ z:Tri 14,initialPos 14 z)=910 := by
    have h:=tri_weight 14
    change 3*(∑ z:Tri 14,initialPos 14 z)=14*(14-1)*(14+1) at h
    omega
  have ht1 : Fintype.card (Tri 37)=666 := by have h:=tri_card 37;omega
  have hw1 : (∑ z:Tri 37,(37-z.2.val))=16872 := by have h:=tri_weight 37;omega
  have hm1 : Fintype.card (Tri (14+1))=105 := by have h:=tri_card (14+1);omega
  apply two_step_hilbert 5 vec_2_2_2_1
  · decide
  all_goals norm_num [hn,hs,ht,hw,ht1,hw1,hm1]
  change 5670 ≤ ∑ z:Tri 37,(37-z.2.val)
  rw [hw1]
  decide

def vec_2_2_1_1_1:Fin 14→ℕ := ![4,4,4,4,4,4,4,4,4,4,5,5,5,5]
theorem poly_2_2_1_1_1 : weightFuel 7 ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) (fun d _=>B 7 (-(d:ℤ)))=descentPoly 7 vec_2_2_1_1_1 := by
  rw [wt_2_2_1_1_1]
  unfold descentPoly
  simp [vec_2_2_1_1_1,Fin.sum_univ_succ] <;> ring
theorem hilbert_2_2_1_1_1 : MacaulayAt 7 (weightFuel 7 ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) (fun d _=>B 7 (-(d:ℤ)))) := by
  rw [←hilbertAt_iff_macaulay,poly_2_2_1_1_1]
  have hn : Fintype.card (Σ i:Fin 14,Fin (vec_2_2_1_1_1 i))=60 := by
    rw [initial_card]
    norm_num [vec_2_2_1_1_1,Fin.sum_univ_succ]
  have hs : (∑ z:Σ i:Fin 14,Fin (vec_2_2_1_1_1 i),initialNeg vec_2_2_1_1_1 z)=740 := by
    rw [initialNeg_weight_range]
    norm_num [vec_2_2_1_1_1,Fin.sum_univ_succ,Finset.sum_range_succ]
  have ht : Fintype.card (Tri 14)=91 := by have h:=tri_card 14;omega
  have hw : (∑ z:Tri 14,initialPos 14 z)=910 := by
    have h:=tri_weight 14
    change 3*(∑ z:Tri 14,initialPos 14 z)=14*(14-1)*(14+1) at h
    omega
  have ht1 : Fintype.card (Tri 31)=465 := by have h:=tri_card 31;omega
  have hw1 : (∑ z:Tri 31,(31-z.2.val))=9920 := by have h:=tri_weight 31;omega
  have hm1 : Fintype.card (Tri (14+1))=105 := by have h:=tri_card (14+1);omega
  apply two_step_hilbert 5 vec_2_2_1_1_1
  · decide
  all_goals norm_num [hn,hs,ht,hw,ht1,hw1,hm1]
  change 6300 ≤ ∑ z:Tri 31,(31-z.2.val)
  rw [hw1]
  decide

def vec_4_4:Fin 14→ℕ := ![1,2,2,2,2,2,2,3,3,3,3,3,3,4]
theorem poly_4_4 : weightFuel 8 ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3)} : Finset (ℕ×ℕ)) (fun d _=>B 8 (-(d:ℤ)))=descentPoly 8 vec_4_4 := by
  rw [wt_4_4]
  unfold descentPoly
  simp [vec_4_4,Fin.sum_univ_succ] <;> ring
theorem hilbert_4_4 : MacaulayAt 8 (weightFuel 8 ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3)} : Finset (ℕ×ℕ)) (fun d _=>B 8 (-(d:ℤ)))) := by
  rw [←hilbertAt_iff_macaulay,poly_4_4]
  have hn : Fintype.card (Σ i:Fin 14,Fin (vec_4_4 i))=35 := by
    rw [initial_card]
    norm_num [vec_4_4,Fin.sum_univ_succ]
  have hs : (∑ z:Σ i:Fin 14,Fin (vec_4_4 i),initialNeg vec_4_4 z)=460 := by
    rw [initialNeg_weight_range]
    norm_num [vec_4_4,Fin.sum_univ_succ,Finset.sum_range_succ]
  have ht : Fintype.card (Tri 14)=91 := by have h:=tri_card 14;omega
  have hw : (∑ z:Tri 14,initialPos 14 z)=910 := by
    have h:=tri_weight 14
    change 3*(∑ z:Tri 14,initialPos 14 z)=14*(14-1)*(14+1) at h
    omega
  have ht1 : Fintype.card (Tri 56)=1540 := by have h:=tri_card 56;omega
  have hw1 : (∑ z:Tri 56,(56-z.2.val))=58520 := by have h:=tri_weight 56;omega
  have hm1 : Fintype.card (Tri (14+1))=105 := by have h:=tri_card (14+1);omega
  apply two_step_hilbert 6 vec_4_4
  · decide
  all_goals norm_num [hn,hs,ht,hw,ht1,hw1,hm1]
  change 3675 ≤ ∑ z:Tri 56,(56-z.2.val)
  rw [hw1]
  decide

def vec_3_1_1_1_1_1:Fin 21→ℕ := ![5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5]
theorem poly_3_1_1_1_1_1 : weightFuel 8 ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) (fun d _=>B 8 (-(d:ℤ)))=descentPoly 8 vec_3_1_1_1_1_1 := by
  rw [wt_3_1_1_1_1_1]
  unfold descentPoly
  simp [vec_3_1_1_1_1_1,Fin.sum_univ_succ] <;> ring
theorem hilbert_3_1_1_1_1_1 : MacaulayAt 8 (weightFuel 8 ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) (fun d _=>B 8 (-(d:ℤ)))) := by
  rw [←hilbertAt_iff_macaulay,poly_3_1_1_1_1_1]
  have hn : Fintype.card (Σ i:Fin 21,Fin (vec_3_1_1_1_1_1 i))=105 := by
    rw [initial_card]
    norm_num [vec_3_1_1_1_1_1,Fin.sum_univ_succ]
  have hs : (∑ z:Σ i:Fin 21,Fin (vec_3_1_1_1_1_1 i),initialNeg vec_3_1_1_1_1_1 z)=1995 := by
    rw [initialNeg_weight_range]
    norm_num [vec_3_1_1_1_1_1,Fin.sum_univ_succ,Finset.sum_range_succ]
  have ht : Fintype.card (Tri 21)=210 := by have h:=tri_card 21;omega
  have hw : (∑ z:Tri 21,initialPos 21 z)=3080 := by
    have h:=tri_weight 21
    change 3*(∑ z:Tri 21,initialPos 21 z)=21*(21-1)*(21+1) at h
    omega
  have ht1 : Fintype.card (Tri 105)=5460 := by have h:=tri_card 105;omega
  have hw1 : (∑ z:Tri 105,(105-z.2.val))=385840 := by have h:=tri_weight 105;omega
  have hm1 : Fintype.card (Tri (21+1))=231 := by have h:=tri_card (21+1);omega
  apply two_step_hilbert 6 vec_3_1_1_1_1_1
  · decide
  all_goals norm_num [hn,hs,ht,hw,ht1,hw1,hm1]
  change 24255 ≤ ∑ z:Tri 105,(105-z.2.val)
  rw [hw1]
  decide

def vec_2_2_2_2:Fin 14→ℕ := ![3,4,4,4,4,4,4,5,5,5,5,5,5,6]
theorem poly_2_2_2_2 : weightFuel 8 ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)} : Finset (ℕ×ℕ)) (fun d _=>B 8 (-(d:ℤ)))=descentPoly 8 vec_2_2_2_2 := by
  rw [wt_2_2_2_2]
  unfold descentPoly
  simp [vec_2_2_2_2,Fin.sum_univ_succ] <;> ring
theorem hilbert_2_2_2_2 : MacaulayAt 8 (weightFuel 8 ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)} : Finset (ℕ×ℕ)) (fun d _=>B 8 (-(d:ℤ)))) := by
  rw [←hilbertAt_iff_macaulay,poly_2_2_2_2]
  have hn : Fintype.card (Σ i:Fin 14,Fin (vec_2_2_2_2 i))=63 := by
    rw [initial_card]
    norm_num [vec_2_2_2_2,Fin.sum_univ_succ]
  have hs : (∑ z:Σ i:Fin 14,Fin (vec_2_2_2_2 i),initialNeg vec_2_2_2_2 z)=768 := by
    rw [initialNeg_weight_range]
    norm_num [vec_2_2_2_2,Fin.sum_univ_succ,Finset.sum_range_succ]
  have ht : Fintype.card (Tri 14)=91 := by have h:=tri_card 14;omega
  have hw : (∑ z:Tri 14,initialPos 14 z)=910 := by
    have h:=tri_weight 14
    change 3*(∑ z:Tri 14,initialPos 14 z)=14*(14-1)*(14+1) at h
    omega
  have ht1 : Fintype.card (Tri 28)=378 := by have h:=tri_card 28;omega
  have hw1 : (∑ z:Tri 28,(28-z.2.val))=7308 := by have h:=tri_weight 28;omega
  have hm1 : Fintype.card (Tri (14+1))=105 := by have h:=tri_card (14+1);omega
  apply two_step_hilbert 6 vec_2_2_2_2
  · decide
  all_goals norm_num [hn,hs,ht,hw,ht1,hw1,hm1]
  change 6615 ≤ ∑ z:Tri 28,(28-z.2.val)
  rw [hw1]
  decide

def vec_2_2_1_1_1_1:Fin 20→ℕ := ![5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,6,6,6,6,6]
theorem poly_2_2_1_1_1_1 : weightFuel 8 ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) (fun d _=>B 8 (-(d:ℤ)))=descentPoly 8 vec_2_2_1_1_1_1 := by
  rw [wt_2_2_1_1_1_1]
  unfold descentPoly
  simp [vec_2_2_1_1_1_1,Fin.sum_univ_succ] <;> ring
theorem hilbert_2_2_1_1_1_1 : MacaulayAt 8 (weightFuel 8 ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) (fun d _=>B 8 (-(d:ℤ)))) := by
  rw [←hilbertAt_iff_macaulay,poly_2_2_1_1_1_1]
  have hn : Fintype.card (Σ i:Fin 20,Fin (vec_2_2_1_1_1_1 i))=105 := by
    rw [initial_card]
    norm_num [vec_2_2_1_1_1_1,Fin.sum_univ_succ]
  have hs : (∑ z:Σ i:Fin 20,Fin (vec_2_2_1_1_1_1 i),initialNeg vec_2_2_1_1_1_1 z)=1875 := by
    rw [initialNeg_weight_range]
    norm_num [vec_2_2_1_1_1_1,Fin.sum_univ_succ,Finset.sum_range_succ]
  have ht : Fintype.card (Tri 20)=190 := by have h:=tri_card 20;omega
  have hw : (∑ z:Tri 20,initialPos 20 z)=2660 := by
    have h:=tri_weight 20
    change 3*(∑ z:Tri 20,initialPos 20 z)=20*(20-1)*(20+1) at h
    omega
  have ht1 : Fintype.card (Tri 85)=3570 := by have h:=tri_card 85;omega
  have hw1 : (∑ z:Tri 85,(85-z.2.val))=204680 := by have h:=tri_weight 85;omega
  have hm1 : Fintype.card (Tri (20+1))=210 := by have h:=tri_card (20+1);omega
  apply two_step_hilbert 6 vec_2_2_1_1_1_1
  · decide
  all_goals norm_num [hn,hs,ht,hw,ht1,hw1,hm1]
  change 22050 ≤ ∑ z:Tri 85,(85-z.2.val)
  rw [hw1]
  decide

def vec_2_2_1_1_1_1_1:Fin 27→ℕ := ![6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7]
theorem poly_2_2_1_1_1_1_1 : weightFuel 9 ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) (fun d _=>B 9 (-(d:ℤ)))=descentPoly 9 vec_2_2_1_1_1_1_1 := by
  rw [wt_2_2_1_1_1_1_1]
  unfold descentPoly
  simp [vec_2_2_1_1_1_1_1,Fin.sum_univ_succ] <;> ring
theorem hilbert_2_2_1_1_1_1_1 : MacaulayAt 9 (weightFuel 9 ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) (fun d _=>B 9 (-(d:ℤ)))) := by
  rw [←hilbertAt_iff_macaulay,poly_2_2_1_1_1_1_1]
  have hn : Fintype.card (Σ i:Fin 27,Fin (vec_2_2_1_1_1_1_1 i))=168 := by
    rw [initial_card]
    norm_num [vec_2_2_1_1_1_1_1,Fin.sum_univ_succ]
  have hs : (∑ z:Σ i:Fin 27,Fin (vec_2_2_1_1_1_1_1 i),initialNeg vec_2_2_1_1_1_1_1 z)=4095 := by
    rw [initialNeg_weight_range]
    norm_num [vec_2_2_1_1_1_1_1,Fin.sum_univ_succ,Finset.sum_range_succ]
  have ht : Fintype.card (Tri 27)=351 := by have h:=tri_card 27;omega
  have hw : (∑ z:Tri 27,initialPos 27 z)=6552 := by
    have h:=tri_weight 27
    change 3*(∑ z:Tri 27,initialPos 27 z)=27*(27-1)*(27+1) at h
    omega
  have ht1 : Fintype.card (Tri 183)=16653 := by have h:=tri_card 183;omega
  have hw1 : (∑ z:Tri 183,(183-z.2.val))=2042768 := by have h:=tri_weight 183;omega
  have hm1 : Fintype.card (Tri (27+1))=378 := by have h:=tri_card (27+1);omega
  apply two_step_hilbert 7 vec_2_2_1_1_1_1_1
  · decide
  all_goals norm_num [hn,hs,ht,hw,ht1,hw1,hm1]
  change 63504 ≤ ∑ z:Tri 183,(183-z.2.val)
  rw [hw1]
  decide

end BrentiHilbert
