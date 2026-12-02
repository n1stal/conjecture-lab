module

public import LadderFamilyCuts

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace VerkamaSharp
noncomputable section
open D5.S3.Combinatorics.Permutation.Verkama62Local

theorem cadj_irrefl {r : ℕ} (a : Role r) : ¬ cadj a a := by
  simp [cadj,standardLadderAdj]

theorem crossing_after_delete {r : ℕ} (hr : 2 ≤ r) (P : Role r → Prop)
    (l u w : Role r) (hl : P l) (hu : ¬P u) (hlw : l≠w) (huw : u≠w) :
    ∃ a b : Role r, a≠w ∧ b≠w ∧ P a ∧ ¬P b ∧ cadj a b := by
  by_contra hh
  have hs : ∀ a b : Role r, a≠w → b≠w → cadj a b → (P a ↔ P b) := by
    intro a b haw hbw he
    constructor
    · intro ha
      by_contra hb
      exact hh ⟨a,b,haw,hbw,ha,hb,he⟩
    · intro hb
      by_contra ha
      exact hh ⟨b,a,hbw,haw,hb,ha,(cadj_symm a b).mp he⟩
  exact hu ((cadj_cut hr w P hs l u hlw huw).mp hl)

theorem separator_left_only {k N r : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) (hr : 2 ≤ r)
    (h : Fin N) (hu : UpSwap k N h.val) (f : Role r ↪ Role N)
    (hf : ∀ a b, roleEdge hk hN (f a) (f b) ↔ cadj a b)
    (u : Role r) (hur : h.val < (f u).1.val) :
    ∀ l : Role r, (f l).1.val ≤ h.val → f l = (h,false) := by
  intro l hl
  by_contra hla
  let P : Role r → Prop := fun a => (f a).1.val ≤ h.val
  have hPl : P l := hl
  have hPu : ¬P u := by dsimp [P]; omega
  have hcut : ∀ a b, P a → ¬P b → cadj a b →
      f a=(h,false) ∨ (f a=(h,true) ∧ (f b).1.val=h.val+1 ∧ (f b).2=false) := by
    intro a b ha hb hab
    exact cross_cut hk hN h hu (f a) (f b) ha (by dsimp [P] at hb; omega) ((hf a b).mpr hab)
  have hA : ∃ w : Role r, f w=(h,false) := by
    by_contra hAn
    have hcut' : ∀ a b, P a → ¬P b → cadj a b →
        f a=(h,true) ∧ (f b).1.val=h.val+1 ∧ (f b).2=false := by
      intro a b ha hb hab
      rcases hcut a b ha hb hab with he|he
      · exact False.elim (hAn ⟨a,he⟩)
      · exact he
    by_cases hBn : ∃ w : Role r, f w=(h,true)
    · obtain ⟨w,hw⟩ := hBn
      have hwP : P w := by dsimp [P]; rw [hw]
      have huw : u≠w := fun he => hPu (he ▸ hwP)
      have hlw : ∀ x : Role r, P x → x=w := by
        intro x hx
        by_contra hne
        obtain ⟨a,b,haw,hbw,ha,hb,hab⟩ := crossing_after_delete hr P x u w hx hPu hne huw
        exact haw (f.injective ((hcut' a b ha hb hab).1.trans hw.symm))
      obtain ⟨b,c,hbc,hab,hac⟩ := cadj_two hr w
      have hnb : ¬P b := fun hp => cadj_irrefl w (by rw [hlw b hp] at hab; exact hab)
      have hnc : ¬P c := fun hp => cadj_irrefl w (by rw [hlw c hp] at hac; exact hac)
      have hb := hcut' w b hwP hnb hab
      have hc := hcut' w c hwP hnc hac
      apply hbc
      apply f.injective
      exact Prod.ext (Fin.ext (hb.2.1.trans hc.2.1.symm)) (hb.2.2.trans hc.2.2.symm)
    · obtain ⟨b,c,hbc,hab,hac⟩ := cadj_two hr l
      have hbl : b≠l := fun he => cadj_irrefl l (he ▸ hab)
      have hcl : c≠l := fun he => cadj_irrefl l (he ▸ hac)
      have hw : ∃ w : Role r, l≠w ∧ u≠w := by
        by_cases hbu : b=u
        · exact ⟨c,hcl.symm,by rw [← hbu];exact hbc⟩
        · exact ⟨b,hbl.symm,Ne.symm hbu⟩
      obtain ⟨w,hlw,huw⟩ := hw
      obtain ⟨a,b,_,_,ha,hb,hab⟩ := crossing_after_delete hr P l u w hPl hPu hlw huw
      exact hBn ⟨a,(hcut' a b ha hb hab).1⟩
  obtain ⟨w,hw⟩ := hA
  have hwP : P w := by dsimp [P]; rw [hw]
  have hlw : l≠w := fun he => hla (he ▸ hw)
  have huw : u≠w := fun he => hPu (he ▸ hwP)
  obtain ⟨a,b,haw,hbw,ha,hb,hab⟩ := crossing_after_delete hr P l u w hPl hPu hlw huw
  rcases hcut a b ha hb hab with he|he
  · exact haw (f.injective (he.trans hw.symm))
  · obtain ⟨hae,hbi,hbb⟩ := he
    have hfb : f b=((f b).1,false) := Prod.ext rfl hbb
    obtain ⟨t1,t2,t3⟩ := separator_triangle hk hN h (f b).1 hu hbi
    have e1 : cadj w a := (hf w a).mp (by rw [hw,hae]; exact t1)
    have e2 : cadj w b := (hf w b).mp (by rw [hw,hfb]; exact t2)
    exact cadj_no_triangle w a b ⟨e1,hab,e2⟩

end
end VerkamaSharp
