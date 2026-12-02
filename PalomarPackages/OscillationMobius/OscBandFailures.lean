module
public import OscRecurrence
public import OscConjecture
@[expose] public section
namespace Oscillation
open scoped BigOperators

theorem evenMu_1 : evenMu 1 = 0 := by
  have h := (actual_exact_sums 1 (by decide)).1
  have hd : (Finset.range 2).filter (fun a=>0<a ∧ a∣1) = {1} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum] at h
  omega

theorem evenMu_2 : evenMu 2 = 0 := by
  have h := (actual_exact_sums 2 (by decide)).1
  have hd : (Finset.range 3).filter (fun a=>0<a ∧ a∣2) = {1,2} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1] at h
  omega

theorem evenMu_3 : evenMu 3 = 3 := by
  have h := (actual_exact_sums 3 (by decide)).1
  have hd : (Finset.range 4).filter (fun a=>0<a ∧ a∣3) = {1,3} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1] at h
  omega

theorem evenMu_4 : evenMu 4 = 9 := by
  have h := (actual_exact_sums 4 (by decide)).1
  have hd : (Finset.range 5).filter (fun a=>0<a ∧ a∣4) = {1,2,4} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1,evenMu_2] at h
  omega

theorem evenMu_5 : evenMu 5 = 15 := by
  have h := (actual_exact_sums 5 (by decide)).1
  have hd : (Finset.range 6).filter (fun a=>0<a ∧ a∣5) = {1,5} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1] at h
  omega

theorem evenMu_6 : evenMu 6 = 21 := by
  have h := (actual_exact_sums 6 (by decide)).1
  have hd : (Finset.range 7).filter (fun a=>0<a ∧ a∣6) = {1,2,3,6} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1,evenMu_2,evenMu_3] at h
  omega

theorem evenMu_7 : evenMu 7 = 36 := by
  have h := (actual_exact_sums 7 (by decide)).1
  have hd : (Finset.range 8).filter (fun a=>0<a ∧ a∣7) = {1,7} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1] at h
  omega

theorem evenMu_9 : evenMu 9 = 60 := by
  have h := (actual_exact_sums 9 (by decide)).1
  have hd : (Finset.range 10).filter (fun a=>0<a ∧ a∣9) = {1,3,9} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1,evenMu_3] at h
  omega

theorem evenMu_10 : evenMu 10 = 66 := by
  have h := (actual_exact_sums 10 (by decide)).1
  have hd : (Finset.range 11).filter (fun a=>0<a ∧ a∣10) = {1,2,5,10} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1,evenMu_2,evenMu_5] at h
  omega

theorem evenMu_11 : evenMu 11 = 99 := by
  have h := (actual_exact_sums 11 (by decide)).1
  have hd : (Finset.range 12).filter (fun a=>0<a ∧ a∣11) = {1,11} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1] at h
  omega

theorem evenMu_12 : evenMu 12 = 87 := by
  have h := (actual_exact_sums 12 (by decide)).1
  have hd : (Finset.range 13).filter (fun a=>0<a ∧ a∣12) = {1,2,3,4,6,12} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1,evenMu_2,evenMu_3,evenMu_4,evenMu_6] at h
  omega

theorem evenMu_14 : evenMu 14 = 132 := by
  have h := (actual_exact_sums 14 (by decide)).1
  have hd : (Finset.range 15).filter (fun a=>0<a ∧ a∣14) = {1,2,7,14} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1,evenMu_2,evenMu_7] at h
  omega

theorem evenMu_35 : evenMu 35 = 1104 := by
  have h := (actual_exact_sums 35 (by decide)).1
  have hd : (Finset.range 36).filter (fun a=>0<a ∧ a∣35) = {1,5,7,35} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1,evenMu_5,evenMu_7] at h
  omega

theorem evenMu_55 : evenMu 55 = 2802 := by
  have h := (actual_exact_sums 55 (by decide)).1
  have hd : (Finset.range 56).filter (fun a=>0<a ∧ a∣55) = {1,5,11,55} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1,evenMu_5,evenMu_11] at h
  omega

theorem evenMu_70 : evenMu 70 = 3408 := by
  have h := (actual_exact_sums 70 (by decide)).1
  have hd : (Finset.range 71).filter (fun a=>0<a ∧ a∣70) = {1,2,5,7,10,14,35,70} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1,evenMu_2,evenMu_5,evenMu_7,evenMu_10,evenMu_14,evenMu_35] at h
  omega

theorem evenMu_77 : evenMu 77 = 5640 := by
  have h := (actual_exact_sums 77 (by decide)).1
  have hd : (Finset.range 78).filter (fun a=>0<a ∧ a∣77) = {1,7,11,77} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1,evenMu_7,evenMu_11] at h
  omega

theorem evenMu_385 : evenMu 385 = 137760 := by
  have h := (actual_exact_sums 385 (by decide)).1
  have hd : (Finset.range 386).filter (fun a=>0<a ∧ a∣385) = {1,5,7,11,35,55,77,385} := by decide
  unfold A divisorSum at h
  rw [hd] at h
  norm_num [evenSum,evenMu_1,evenMu_5,evenMu_7,evenMu_11,evenMu_35,evenMu_55,evenMu_77] at h
  omega

theorem oddMu_1 : oddMu 1 = 0 := by
  have h := (actual_exact_sums 1 (by decide)).2
  have hd : (Finset.range 2).filter (fun a=>0<a ∧ a∣1) = {1} := by decide
  unfold B divisorSum at h
  rw [hd] at h
  norm_num [oddSum] at h
  omega

theorem oddMu_7 : oddMu 7 = 42 := by
  have h := (actual_exact_sums 7 (by decide)).2
  have hd : (Finset.range 8).filter (fun a=>0<a ∧ a∣7) = {1,7} := by decide
  unfold B divisorSum at h
  rw [hd] at h
  norm_num [oddSum,oddMu_1] at h
  omega

theorem M13_formula : M 13=42 := by
  have h:=oddMu_7
  norm_num [oddMu] at h
  unfold M W
  rw [h]
  decide

theorem M16_formula : M 16=60 := by
  have h:=evenMu_9
  norm_num [evenMu] at h
  have h' : mu (piece 16 0)=-60 := by omega
  unfold M W
  rw [h']
  decide

theorem M22_formula : M 22=87 := by
  have h:=evenMu_12
  norm_num [evenMu] at h
  have h' : mu (piece 22 0)=-87 := by omega
  unfold M W
  rw [h']
  decide

theorem M138_formula : M 138=3408 := by
  have h:=evenMu_70
  norm_num [evenMu] at h
  have h' : mu (piece 138 0)=-3408 := by omega
  unfold M W
  rw [h']
  decide

theorem M768_formula : M 768=137760 := by
  have h:=evenMu_385
  norm_num [evenMu] at h
  have h' : mu (piece 768 0)=-137760 := by omega
  unfold M W
  rw [h']
  decide

theorem conjecture_21_printed_false : ¬Conjecture21 := by
  rintro ⟨a,b,c,d,e,f,g,_ha,_hab,_hbc,_hcd,_hde,_hef,hfg,_hg,h⟩
  obtain ⟨_,_,_,_,_,_,h16,_,_,_,_,h13⟩ := h 1 (by decide)
  have h16' := h16.2
  have h13' := h13.1
  change Eprint 16≤f at h16'
  change g≤Oprint 13 at h13'
  norm_num [Eprint,M16_formula] at h16'
  norm_num [Oprint,M13_formula] at h13'
  linarith

theorem conjecture_21_corrected_false : ¬Conjecture21Corrected := by
  rintro ⟨a,b,c,d,e,f,g,_ha,_hab,hbc,_hcd,_hde,_hef,_hfg,_hg,h⟩
  obtain ⟨h22,_,_,_,_,_,_,_,_,_,_,_⟩ := h 1 (by decide)
  obtain ⟨_,_,_,_,h138,_,_,_,_,_,_,_⟩ := h 11 (by decide)
  have h22' := h22.2
  have h138' := h138.1
  change Ehalf 22≤b at h22'
  change c≤Ehalf 138 at h138'
  norm_num [Ehalf,M22_formula] at h22'
  norm_num [Ehalf,M138_formula] at h138'
  linarith

/-- Independent second corrected-band conflict: third band vs top band. -/
theorem corrected_top_conflict : Ehalf 768 < Ehalf 16 := by
  norm_num [Ehalf,M768_formula,M16_formula]

#print axioms conjecture_21_printed_false
#print axioms conjecture_21_corrected_false
#print axioms corrected_top_conflict
end Oscillation
