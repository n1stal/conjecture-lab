module

public import LadderFamilySeparator

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace VerkamaSharp
noncomputable section
open D5.S3.Combinatorics.Permutation.Verkama62Local

theorem family_start {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) :
    EarRun (familyPerm hk hN) (rungPrefix hN 2) ∧
    inversions (familyPerm hk hN) (rungPrefix hN 2) = 4 := by
  let i : Fin N := ⟨0,by omega⟩
  let j : Fin N := ⟨1,by omega⟩
  let a := posEquiv hN (i,false)
  let b := posEquiv hN (j,false)
  let c := posEquiv hN (i,true)
  let d := posEquiv hN (j,true)
  have hi : i.val=0 := rfl
  have hj : j.val=1 := rfl
  have hsi := swap_first hk i hi
  have hsj : 1 ≤ (indexSwap k N j).val := by
    have hnd : ¬DownSwap k j.val := by
      unfold DownSwap
      rw [hj,Nat.mod_eq_of_lt (by omega : 1 < k+1)]
      omega
    have := swap_nondecreasing_at (N:=N) j hnd
    omega
  have hab : a < b := by
    change a.val < b.val
    dsimp [a,b]
    rw [role_Apos,role_Apos,posA_mono]; omega
  have hbc : b < c := by
    change b.val < c.val
    dsimp [b,c]
    rw [role_Apos,role_Bpos,posA_posB hN j.isLt i.isLt]
  have hcd : c < d := by
    change c.val < d.val
    dsimp [c,d]
    rw [role_Bpos,role_Bpos,posB_mono i.isLt j.isLt]; omega
  have hcv : familyPerm hk hN c < familyPerm hk hN d := by
    change (familyPerm hk hN c).val < (familyPerm hk hN d).val
    dsimp [c,d]
    rw [family_valB,family_valB,posA_mono]; omega
  have hda : familyPerm hk hN d < familyPerm hk hN a := by
    change (familyPerm hk hN d).val < (familyPerm hk hN a).val
    dsimp [d,a]
    rw [family_valB,family_valA,posA_posB hN j.isLt (indexSwap k N i).isLt]; omega
  have hav : familyPerm hk hN a < familyPerm hk hN b := by
    change (familyPerm hk hN a).val < (familyPerm hk hN b).val
    dsimp [a,b]
    rw [family_valA,family_valA,posB_mono (indexSwap k N i).isLt (indexSwap k N j).isLt]; omega
  rw [prefix_two hN]
  change EarRun (familyPerm hk hN) {a,b,c,d} ∧ inversions (familyPerm hk hN) {a,b,c,d}=4
  exact ⟨EarRun.square _ _ _ _ hab hbc hcd hcv hda hav,(square_counts _ _ _ _ _ hab hbc hcd hcv hda hav).2⟩

theorem family_increment {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N)
    (i : Fin N) (hi : 2 ≤ i.val) (hr : EarRun (familyPerm hk hN) (rungPrefix hN i.val)) :
    EarRun (familyPerm hk hN) (rungPrefix hN (i.val+1)) ∧
    inversions (familyPerm hk hN) (rungPrefix hN (i.val+1)) =
      inversions (familyPerm hk hN) (rungPrefix hN i.val) + 3 + (if DownSwap k i.val then 1 else 0) := by
  by_cases hd : DownSwap k i.val
  · let j : Fin N := ⟨i.val-1,by have := i.isLt; omega⟩
    let A := posEquiv hN (i,false)
    let B := posEquiv hN (i,true)
    let S := rungPrefix hN i.val
    let π := familyPerm hk hN
    have ha : A ∉ S := by
      dsimp [A,S]; rw [prefix_mem]; simp
    have hb : B ∉ insert A S := by
      dsimp [A,B,S]
      simp [prefix_mem]
    have hne : posEquiv hN (j,false) ≠ posEquiv hN (j,true) := by simp
    have hne' : posEquiv hN (j,false) ≠ A := by
      intro he
      have h := congrArg (fun p : Role N => p.1.val) ((posEquiv hN).injective he)
      change j.val = i.val at h
      dsimp [j] at h
      omega
    obtain ⟨hn1,hn2⟩ := separator_neighbors hk hN i hi hd
    change neighbours π S A = {posEquiv hN (j,false),posEquiv hN (j,true)} at hn1
    change neighbours π (insert A S) B = {posEquiv hN (j,false),A} at hn2
    have hc1 : (neighbours π S A).card = 2 := by rw [hn1]; simp [hne]
    have hc2 : (neighbours π (insert A S) B).card = 2 := by rw [hn2]; simp [hne']
    rw [prefix_succ hN]
    change EarRun π (insert A (insert B S)) ∧
      inversions π (insert A (insert B S)) = inversions π S+3+(if DownSwap k i.val then 1 else 0)
    rw [Finset.insert_comm]
    refine ⟨EarRun.singleton (EarRun.singleton hr A ha (by change 2 ≤ (neighbours π S A).card; rw [hc1])) B hb (by change 2 ≤ (neighbours π (insert A S) B).card; rw [hc2]),?_⟩
    rw [inversions_insert π (insert A S) B hb,inversions_insert π S A ha,hc1,hc2,if_pos hd]
  · let e := ordinaryDouble hk hN i hi hd
    rw [prefix_succ hN]
    change EarRun (familyPerm hk hN) (insert e.u (insert e.v (rungPrefix hN i.val))) ∧
      inversions (familyPerm hk hN) (insert e.u (insert e.v (rungPrefix hN i.val))) = _
    rw [e.inversion_increment,if_neg hd,Nat.add_zero]
    exact ⟨EarRun.double hr e,rfl⟩

theorem family_prefix {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m ≤ N) :
    EarRun (familyPerm hk hN) (rungPrefix hN m) ∧
    inversions (familyPerm hk hN) (rungPrefix hN m) = 3*m - 2 + (m-1)/(k+1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm2 : m=2
    · subst m
      obtain ⟨hr,hc⟩ := family_start hk hN
      refine ⟨hr,?_⟩
      rw [hc]
      simp [Nat.div_eq_of_lt (by omega : 1<k+1)]
    · let i : Fin N := ⟨m-1,by omega⟩
      have hm' : i.val+1=m := by dsimp [i]; omega
      have hi : 2 ≤ i.val := by dsimp [i]; omega
      obtain ⟨hr,hc⟩ := ih i.val (by omega) hi (by omega)
      obtain ⟨hr',hc'⟩ := family_increment hk hN i hi hr
      rw [← hm']
      refine ⟨hr',?_⟩
      rw [hc',hc]
      by_cases hd : DownSwap k i.val
      · rw [if_pos hd]
        have hh := Nat.succ_div_of_mod_eq_zero (a:=i.val-1) (b:=k+1) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ i.val)] using hd.1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)] at hh
        rw [Nat.add_sub_cancel,hh]; omega
      · rw [if_neg hd]
        have hn : i.val%(k+1)≠0 := by intro hh; exact hd ⟨hh,by omega⟩
        have hh := Nat.succ_div_of_mod_ne_zero (a:=i.val-1) (b:=k+1) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ i.val)] using hn)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)] at hh
        rw [Nat.add_sub_cancel,hh]; omega

end
end VerkamaSharp
