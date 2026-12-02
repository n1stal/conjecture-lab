module

public import LadderFamily

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace VerkamaSharp
noncomputable section
open D5.S3.Combinatorics.Permutation.Verkama62Local

theorem swap_up_iff {k N : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    (indexSwap k N i).val = i.val+1 ↔ UpSwap k N i.val := by
  by_cases hu : UpSwap k N i.val
  · simp [hu,swap_val_up i hu]
  · by_cases hd : DownSwap k i.val
    · rw [swap_val_down hk i hd]
      simp only [hu,iff_false]
      omega
    · rw [swap_val_fixed i hu hd]
      simp only [hu,iff_false]
      omega

theorem swap_inv_iff {k N : ℕ} (hk : 1 ≤ k) (i j : Fin N) (hij : i.val < j.val) :
    (indexSwap k N j).val < (indexSwap k N i).val ↔
      j.val = i.val+1 ∧ UpSwap k N i.val := by
  constructor
  · intro h
    have hi := swap_val_close (k:=k) i
    have hj := swap_val_close (k:=k) j
    have hji : j.val=i.val+1 := by omega
    have hs : (indexSwap k N i).val = i.val+1 := by omega
    exact ⟨hji,(swap_up_iff hk i).mp hs⟩
  · rintro ⟨hji,hu⟩
    have hdj : DownSwap k j.val := by
      unfold DownSwap
      rw [hji]
      exact ⟨hu.1,by omega⟩
    rw [swap_val_up i hu,swap_val_down hk j hdj,hji]
    omega

theorem swap_first {k N : ℕ} (hk : 1 ≤ k) (i : Fin N) (hi : i.val = 0) :
    (indexSwap k N i).val = 0 := by
  have hu : ¬UpSwap k N i.val := by
    intro h
    have hm := up_mod h
    rw [hi,Nat.zero_mod] at hm
    omega
  have hd : ¬DownSwap k i.val := by unfold DownSwap; omega
  rw [swap_val_fixed i hu hd,hi]

theorem swap_nondecreasing_at {k N : ℕ} (i : Fin N) (hd : ¬DownSwap k i.val) :
    i.val ≤ (indexSwap k N i).val := by
  by_cases hu : UpSwap k N i.val
  · rw [swap_val_up i hu]; omega
  · rw [swap_val_fixed i hu hd]

def rungPrefix {N : ℕ} (hN : 2 ≤ N) (m : ℕ) : Finset (Fin (2*N)) :=
  (Finset.univ.filter (fun a : Role N => a.1.val < m)).map (posEquiv hN).toEmbedding

theorem prefix_mem {N : ℕ} (hN : 2 ≤ N) (m : ℕ) (a : Role N) :
    posEquiv hN a ∈ rungPrefix hN m ↔ a.1.val < m := by
  simp [rungPrefix,Finset.mem_map]

theorem prefix_succ {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    rungPrefix hN (i.val+1) =
      insert (posEquiv hN (i,false)) (insert (posEquiv hN (i,true)) (rungPrefix hN i.val)) := by
  ext x
  obtain ⟨⟨j,b⟩,rfl⟩ := (posEquiv hN).surjective x
  simp only [prefix_mem,Finset.mem_insert,(posEquiv hN).apply_eq_iff_eq]
  cases b
  · simp only [Prod.mk.injEq,and_true,true_and,Bool.false_eq_true,and_false,or_false,false_or]
    constructor
    · intro h
      by_cases hji : j.val=i.val
      · left; exact Fin.ext hji
      · right; omega
    · intro h
      rcases h with h|h
      · have he := congrArg Fin.val h; omega
      · omega
  · simp only [Prod.mk.injEq,and_true,true_and,Bool.true_eq_false,and_false,false_or]
    constructor
    · intro h
      by_cases hji : j.val=i.val
      · left; exact Fin.ext hji
      · right; omega
    · rintro (rfl|h) <;> omega

theorem prefix_two {N : ℕ} (hN : 2 ≤ N) :
    rungPrefix hN 2 = {posEquiv hN (⟨0,by omega⟩,false),posEquiv hN (⟨1,by omega⟩,false),
      posEquiv hN (⟨0,by omega⟩,true),posEquiv hN (⟨1,by omega⟩,true)} := by
  ext x
  obtain ⟨⟨j,b⟩,rfl⟩ := (posEquiv hN).surjective x
  simp only [prefix_mem,Finset.mem_insert,Finset.mem_singleton,(posEquiv hN).apply_eq_iff_eq]
  cases b <;> simp <;> constructor
  all_goals
    intro h
    first
    | have hj : j.val=0 ∨ j.val=1 := by omega
      rcases hj with hp|hp
      · left; exact Fin.ext hp
      · right; exact Fin.ext hp
    | rcases h with rfl|rfl <;> simp

theorem prefix_all {N : ℕ} (hN : 2 ≤ N) : rungPrefix hN N = Finset.univ := by
  ext x
  obtain ⟨a,rfl⟩ := (posEquiv hN).surjective x
  simp [prefix_mem,a.1.isLt]

/-- Ordinary new rungs are exact northeast double ears. -/
def ordinaryDouble {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) (i : Fin N)
    (hi : 2 ≤ i.val) (hd : ¬DownSwap k i.val) :
    Double (familyPerm hk hN) (rungPrefix hN i.val) := by
  let j : Fin N := ⟨i.val-1,by have := i.isLt; omega⟩
  let y := indexSwap k N j
  have hj : j.val+1=i.val := by dsimp [j]; omega
  have hju : ¬UpSwap k N j.val := by
    intro h
    apply hd
    unfold DownSwap
    rw [← hj]
    exact ⟨h.1,by omega⟩
  have hyl : y.val < i.val := by
    have hc := swap_val_close (k:=k) j
    have hne : (indexSwap k N j).val ≠ j.val+1 := fun h => hju ((swap_up_iff hk j).mp h)
    dsimp [y]
    omega
  have hsy : (indexSwap k N y).val = j.val := by
    dsimp [y]
    rw [swap_involutive hk j]
  have hnew : i.val ≤ (indexSwap k N i).val := swap_nondecreasing_at i hd
  have hexcl (a : Fin N) (ha : a.val < i.val) (hne : a ≠ y) :
      (indexSwap k N a).val+1 < i.val := by
    have hc := swap_val_close (k:=k) a
    have hnot : (indexSwap k N a).val ≠ j.val := by
      intro h
      apply hne
      apply (swap_involutive (k:=k) (N:=N) hk).injective
      apply Fin.ext
      omega
    have hnot' : (indexSwap k N a).val ≠ i.val := by
      intro h
      have haj : a.val = j.val := by omega
      have : a=j := Fin.ext haj
      subst a
      exact hju ((swap_up_iff hk j).mp (by omega))
    omega
  refine {
    u := posEquiv hN (i,false), v := posEquiv hN (i,true),
    x := posEquiv hN (j,true), y := posEquiv hN (y,false),
    hx := (prefix_mem hN _ _).2 (by change j.val < i.val; omega),
    hy := (prefix_mem hN _ _).2 hyl,
    hu := by rw [prefix_mem]; change ¬ i.val < i.val; omega,
    hv := by rw [prefix_mem]; change ¬ i.val < i.val; omega,
    hxy := by intro he; have hh := (posEquiv hN).injective he
              exact Bool.noConfusion (congrArg Prod.snd hh),
    hux := ?_, hxv := ?_, hvy := ?_, hyu := ?_,
    old_left := ?_, old_below := ?_
  }
  · change (posEquiv hN (i,false)).val < (posEquiv hN (j,true)).val
    rw [role_Apos,role_Bpos,posA_posB hN i.isLt j.isLt]
    omega
  · change (posEquiv hN (j,true)).val < (posEquiv hN (i,true)).val
    rw [role_Bpos,role_Bpos,posB_mono j.isLt i.isLt]
    omega
  · change (familyPerm hk hN (posEquiv hN (i,true))).val <
      (familyPerm hk hN (posEquiv hN (y,false))).val
    rw [family_valB,family_valA,posA_posB hN i.isLt (indexSwap k N y).isLt,hsy]
    omega
  · change (familyPerm hk hN (posEquiv hN (y,false))).val <
      (familyPerm hk hN (posEquiv hN (i,false))).val
    rw [family_valA,family_valA,posB_mono (indexSwap k N y).isLt (indexSwap k N i).isLt,hsy]
    omega
  · intro p hp hne
    obtain ⟨⟨a,b⟩,rfl⟩ := (posEquiv hN).surjective p
    have ha := (prefix_mem hN _ _).mp hp
    change a.val < i.val at ha
    cases b
    · change (posEquiv hN (a,false)).val < (posEquiv hN (i,false)).val
      rw [role_Apos,role_Apos,posA_mono]
      exact ha
    · have haj : a.val ≠ j.val := by
        intro he; apply hne; rw [Fin.ext he]
      change (posEquiv hN (a,true)).val < (posEquiv hN (i,false)).val
      rw [role_Bpos,role_Apos]
      have h := posA_posB hN i.isLt a.isLt
      have hn := posA_ne_posB hN i.isLt a.isLt
      omega
  · intro p hp hne
    obtain ⟨⟨a,b⟩,rfl⟩ := (posEquiv hN).surjective p
    have ha := (prefix_mem hN _ _).mp hp
    change a.val < i.val at ha
    cases b
    · have hax : a ≠ y := by intro he; apply hne; rw [he]
      have hbound := hexcl a ha hax
      change (familyPerm hk hN (posEquiv hN (a,false))).val <
        (familyPerm hk hN (posEquiv hN (i,true))).val
      rw [family_valA,family_valB]
      have h := posA_posB hN i.isLt (indexSwap k N a).isLt
      have hn := posA_ne_posB hN i.isLt (indexSwap k N a).isLt
      omega
    · change (familyPerm hk hN (posEquiv hN (a,true))).val <
        (familyPerm hk hN (posEquiv hN (i,true))).val
      rw [family_valB,family_valB,posA_mono]
      exact ha

end
end VerkamaSharp
