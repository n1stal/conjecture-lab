module

public import PancakeMixedRow

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n : ℕ}

theorem fiberMean_filter (B : Bond (n+1)) (f : Deck 2 (n+1) → ℂ) :
    fiberMean B f = ∑ g : Deck 2 (n+1), if B∈bondSet g then f g else 0 := by
  classical
  unfold fiberMean
  rw [←sum_filter]
  exact (Finset.sum_subtype (p:=fun g : Deck 2 (n+1) => B∈bondSet g)
    (Finset.univ.filter (fun g : Deck 2 (n+1) => B∈bondSet g))
    (by intro g; simp) f).symm

theorem fiberMean_lift (B : Bond (n+1)) (r : Fin (n+1) → ZMod 2)
    (u : Equiv.Perm (Fin (n+1)) → ℂ) :
    fiberMean B (lift r u) =
      ∑ p : Equiv.Perm (Fin (n+1)), ∑ c : Fin (n+1) → ZMod 2,
        if B∈bondSet ⟨p,c⟩ then phase r c*u p else 0 := by
  rw [fiberMean_filter,sum_deck_prod]
  rfl

def toggle (z : Fin n) (c : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i => c i + if i=z then 1 else 0

@[simp] theorem toggle_at (z : Fin n) (c : Fin n → ZMod 2) : toggle z c z=c z+1 := by simp [toggle]

@[simp] theorem toggle_else (z i : Fin n) (c : Fin n → ZMod 2) (h:i≠z) :
    toggle z c i=c i := by simp [toggle,h]

theorem toggle_involutive (z : Fin n) : Function.Involutive (toggle z) := by
  intro c
  funext i
  by_cases h:i=z
  · subst i
    have h11 : (1:ZMod 2)+1=0 := by decide
    simp [toggle,add_assoc,h11]
  · simp [toggle,h]

def toggleEquiv (z : Fin n) : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
  (toggle_involutive z).toPerm _

theorem phase_toggle (r c : Fin n → ZMod 2) (z : Fin n) :
    phase r (toggle z c)=phase r c*root (r z) := by
  unfold phase toggle
  simp only [mul_add,sum_add_distrib,root_add]
  congr 1
  congr 1
  rw [Finset.sum_eq_single z]
  · simp
  · intro i hi hiz
    simp [hiz]
  · simp

theorem phase_single (x : Fin n) (c : Fin n → ZMod 2) :
    phase (singleCharge x (1:ZMod 2)) c=root (c x) := by
  unfold phase singleCharge
  congr 1
  rw [Finset.sum_eq_single x]
  · simp
  · intro i hi hix
    simp [hix]
  · simp

theorem pairFiber_toggle_other (x y z : Fin (n+1)) (a b : ZMod 2)
    (hxz:x≠z) (hyz:y≠z) (p : Equiv.Perm (Fin (n+1))) (c : Fin (n+1)→ZMod 2) :
    pairFiber x y a b ⟨p,toggle z c⟩ ↔ pairFiber x y a b ⟨p,c⟩ := by
  simp [pairFiber,toggle,hxz,hyz]

theorem tailFiber_toggle_other (y z : Fin (n+1)) (b : ZMod 2)
    (hyz:y≠z) (p : Equiv.Perm (Fin (n+1))) (c : Fin (n+1)→ZMod 2) :
    tailFiber y b ⟨p,toggle z c⟩ ↔ tailFiber y b ⟨p,c⟩ := by
  simp [tailFiber,toggle,hyz]

/-- Exact cancellation of a free charged color coordinate. -/
theorem sum_color_cancel (r : Fin n→ZMod 2) (z:Fin n) (hz:r z=1)
    (P : (Fin n→ZMod 2) → Prop) [DecidablePred P] (hP : ∀ c, P (toggle z c) ↔ P c)
    (u : ℂ) :
    (∑ c : Fin n→ZMod 2, if P c then phase r c*u else 0) = 0 := by
  let S : ℂ := ∑ c : Fin n→ZMod 2, if P c then phase r c*u else 0
  have h : S=-S := by
    calc
      S = ∑ c : Fin n→ZMod 2, if P (toggle z c) then phase r (toggle z c)*u else 0 := by
        exact (toggleEquiv z).sum_comp (fun c=>if P c then phase r c*u else 0) |>.symm
      _ = -S := by
        unfold S
        rw [←sum_neg_distrib]
        apply sum_congr rfl
        intro c hc
        rw [phase_toggle,hz,root_one_two]
        by_cases h : P c
        · rw [ite_eq_left h,ite_eq_left ((hP c).mpr h)]
          ring
        · rw [ite_eq_right h,ite_eq_right (fun hv=>h ((hP c).mp hv)),neg_zero]
  change S=0
  linear_combination (1/2:ℂ)*h

theorem pairBond_mean_free (x y z : Fin (n+1)) (hxy:x≠y) (hxz:x≠z) (hyz:y≠z)
    (a b : ZMod 2) (r : Fin (n+1)→ZMod 2) (hz:r z=1)
    (u : Equiv.Perm (Fin (n+1))→ℂ) : fiberMean (pairBond x y a b) (lift r u)=0 := by
  classical
  rw [fiberMean_lift]
  apply sum_eq_zero
  intro p hp
  apply sum_color_cancel r z hz (fun c=>pairBond x y a b∈bondSet ⟨p,c⟩) _ (u p)
  intro c
  rw [pairBond_mem_iff _ x y hxy a b,pairBond_mem_iff _ x y hxy a b]
  exact pairFiber_toggle_other x y z a b hxz hyz p c

theorem tailBond_mean_free (y z : Fin (n+1)) (hyz:y≠z)
    (b : ZMod 2) (r : Fin (n+1)→ZMod 2) (hz:r z=1)
    (u : Equiv.Perm (Fin (n+1))→ℂ) : fiberMean (tailBond y b) (lift r u)=0 := by
  classical
  rw [fiberMean_lift]
  apply sum_eq_zero
  intro p hp
  apply sum_color_cancel r z hz (fun c=>tailBond y b∈bondSet ⟨p,c⟩) _ (u p)
  intro c
  rw [tailBond_mem_iff,tailBond_mem_iff]
  exact tailFiber_toggle_other y z b hyz p c


def pairCount (x y : Fin n) (a b : ZMod 2) : ℂ :=
  ∑ c : Fin n→ZMod 2, if c x=a ∧ c y=b then 1 else 0

def tailCount (y : Fin n) (b : ZMod 2) : ℂ :=
  ∑ c : Fin n→ZMod 2, if c y=b then 1 else 0

theorem pairCount_shift (x y : Fin n) (hxy:x≠y) (a b : ZMod 2) :
    pairCount x y (a+1) (b+1)=pairCount x y a b := by
  unfold pairCount
  let e := (toggleEquiv x).trans (toggleEquiv y)
  symm
  apply Fintype.sum_equiv e
  intro c
  change (if c x=a ∧ c y=b then (1:ℂ) else 0) =
    (if toggle y (toggle x c) x=a+1 ∧ toggle y (toggle x c) y=b+1 then 1 else 0)
  simp [toggle,hxy,Ne.symm hxy]

theorem sum_pair_single (x y : Fin n) (a b : ZMod 2) (u:ℂ) :
    (∑ c : Fin n→ZMod 2, if c x=a ∧ c y=b then phase (singleCharge x 1) c*u else 0) =
      pairCount x y a b*(root a*u) := by
  unfold pairCount
  rw [sum_mul]
  apply sum_congr rfl
  intro c hc
  by_cases h:c x=a ∧ c y=b
  · simp [h,phase_single,h.1]
  · simp [h]

theorem sum_tail_single (x : Fin n) (a : ZMod 2) (u:ℂ) :
    (∑ c : Fin n→ZMod 2, if c x=a then phase (singleCharge x 1) c*u else 0) =
      tailCount x a*(root a*u) := by
  unfold tailCount
  rw [sum_mul]
  apply sum_congr rfl
  intro c hc
  by_cases h:c x=a
  · simp [h,phase_single]
  · simp [h]

def atZero (i : Fin n) : ℂ := if i.val=0 then 1 else 0

theorem mixed_atZero (p q : Fin n) (h:p≠q) :
    mixedVec atZero p q =
      if q.val=p.val+1 then -1 else if p.val=q.val+1 then 1 else 0 := by
  have hne : p.val≠q.val := fun he=>h (Fin.ext he)
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · rw [mixedVec_short_lt _ _ _ hlt]
    unfold atZero
    have hr : p.rev.val≠0 := by rw [Fin.val_rev]; have:=q.isLt; omega
    have hg : (gapIndex p q).val=0 ↔ q.val=p.val+1 := by rw [gapIndex_ordered_val _ _ hlt]; omega
    have hbad : p.val≠q.val+1 := by omega
    rw [ite_eq_right hr,neg_zero,ite_eq_right hbad]
    by_cases he:q.val=p.val+1
    · rw [ite_eq_left he,ite_eq_left (hg.mpr he)]
      ring
    · rw [ite_eq_right he,ite_eq_right (fun hx=>he (hg.mp hx))]
      ring
  · rw [mixedVec_short_gt _ _ _ hgt]
    unfold atZero
    have hr : q.rev.val≠0 := by rw [Fin.val_rev]; have:=p.isLt; omega
    have hg : (gapIndex q p).val=0 ↔ p.val=q.val+1 := by rw [gapIndex_ordered_val _ _ hgt]; omega
    have hbad : q.val≠p.val+1 := by omega
    rw [ite_eq_right hr,neg_zero,ite_eq_right hbad]
    by_cases he:p.val=q.val+1
    · rw [ite_eq_left he,ite_eq_left (hg.mpr he)]
      ring
    · rw [ite_eq_right he,ite_eq_right (fun hx=>he (hg.mp hx))]
      ring

theorem pairBond_swap (x y : Fin (n+1)) (a b : ZMod 2) :
    pairBond x y a b=pairBond y x (b+1) (a+1) := by
  have h11 : (1:ZMod 2)+1=0 := by decide
  simp [pairBond,add_assoc,h11,Finset.pair_comm]

theorem pairBond_mean_single (x y : Fin (n+1)) (hxy:x≠y) (a b : ZMod 2)
    (u : Equiv.Perm (Fin (n+1))→ℂ) :
    fiberMean (pairBond x y a b) (lift (singleCharge x 1) u)=
      -pairCount x y a b*root a*posInner (fun p=>mixedVec atZero (p x) (p y)) u := by
  classical
  rw [fiberMean_lift]
  unfold posInner
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  have hne : p x≠p y := fun h=>hxy (p.injective h)
  dsimp only
  rw [mixed_atZero _ _ hne]
  by_cases hf:(p y).val=(p x).val+1
  · have hr : (p x).val≠(p y).val+1 := by omega
    rw [ite_eq_left hf]
    simp only [map_neg,map_one,neg_mul]
    have he : (∑ c : Fin (n+1)→ZMod 2,
      if pairBond x y a b∈bondSet ⟨p,c⟩ then phase (singleCharge x 1) c*u p else 0)
      = ∑ c : Fin (n+1)→ZMod 2, if c x=a ∧ c y=b then phase (singleCharge x 1) c*u p else 0 := by
      apply sum_congr rfl
      intro c hc
      have hI : pairBond x y a b∈bondSet ⟨p,c⟩ ↔ c x=a ∧ c y=b := by
        rw [pairBond_mem_iff _ x y hxy a b]
        simp [pairFiber,hf,hr] <;> omega
      by_cases h:c x=a ∧ c y=b
      · rw [ite_eq_left ((hI).mpr h),ite_eq_left h]
      · rw [ite_eq_right (fun ht=>h (hI.mp ht)),ite_eq_right h]
    rw [he,sum_pair_single]
    ring
  · rw [ite_eq_right hf]
    by_cases hr:(p x).val=(p y).val+1
    · rw [ite_eq_left hr]
      simp only [map_one,one_mul]
      have he : (∑ c : Fin (n+1)→ZMod 2,
        if pairBond x y a b∈bondSet ⟨p,c⟩ then phase (singleCharge x 1) c*u p else 0)
        = ∑ c : Fin (n+1)→ZMod 2, if c x=a+1 ∧ c y=b+1 then phase (singleCharge x 1) c*u p else 0 := by
        apply sum_congr rfl
        intro c hc
        have hI : pairBond x y a b∈bondSet ⟨p,c⟩ ↔ c x=a+1 ∧ c y=b+1 := by
          rw [pairBond_mem_iff _ x y hxy a b]
          simp [pairFiber,hf,hr] <;> omega
        by_cases h:c x=a+1 ∧ c y=b+1
        · rw [ite_eq_left ((hI).mpr h),ite_eq_left h]
        · rw [ite_eq_right (fun ht=>h (hI.mp ht)),ite_eq_right h]
      rw [he,sum_pair_single,pairCount_shift x y hxy,root_add,root_one_two]
      ring
    · rw [ite_eq_right hr]
      simp only [map_zero,zero_mul,mul_zero]
      apply sum_eq_zero
      intro c hc
      have he : ¬pairBond x y a b∈bondSet (⟨p,c⟩:Deck 2 (n+1)) := by
        rw [pairBond_mem_iff _ x y hxy a b]
        simp [pairFiber,hf,hr] <;> omega
      exact ite_eq_right he

theorem tailBond_mean_single (x : Fin (n+1)) (b : ZMod 2)
    (u : Equiv.Perm (Fin (n+1))→ℂ) :
    fiberMean (tailBond x b) (lift (singleCharge x 1) u)=
      tailCount x b*root b*posInner (fun p=>atZero (p x).rev) u := by
  classical
  rw [fiberMean_lift]
  unfold posInner
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  have hrev : (p x).rev.val=0 ↔ p x=Fin.last n := by
    rw [Fin.val_rev]
    constructor
    · intro h
      apply Fin.ext
      have := (p x).isLt
      change (p x).val=n
      omega
    · intro h
      rw [h]
      simp
  unfold atZero
  dsimp only
  by_cases h:p x=Fin.last n
  · rw [ite_eq_left (hrev.mpr h)]
    simp only [map_one,one_mul]
    have he : (∑ c : Fin (n+1)→ZMod 2,
      if tailBond x b∈bondSet ⟨p,c⟩ then phase (singleCharge x 1) c*u p else 0)
      = ∑ c : Fin (n+1)→ZMod 2, if c x=b then phase (singleCharge x 1) c*u p else 0 := by
      apply sum_congr rfl
      intro c hc
      have hI : tailBond x b∈bondSet ⟨p,c⟩ ↔ c x=b := by rw [tailBond_mem_iff]; simp [tailFiber,h]
      by_cases hc':c x=b
      · rw [ite_eq_left (hI.mpr hc'),ite_eq_left hc']
      · rw [ite_eq_right (fun ht=>hc' (hI.mp ht)),ite_eq_right hc']
    rw [he,sum_tail_single]
    ring
  · rw [ite_eq_right (fun he=>h (hrev.mp he))]
    simp only [map_zero,zero_mul,mul_zero]
    apply sum_eq_zero
    intro c hc
    have he : ¬tailBond x b∈bondSet (⟨p,c⟩:Deck 2 (n+1)) := by
      rw [tailBond_mem_iff]
      simp [tailFiber,h]
    exact ite_eq_right he


theorem all_bond_mean_single (x : Fin (n+1)) (u : Equiv.Perm (Fin (n+1))→ℂ)
    (ht:posInner (fun p=>atZero (p x).rev) u=0)
    (hm:∀ y : Fin (n+1), x≠y → posInner (fun p=>mixedVec atZero (p x) (p y)) u=0) :
    ∀ B : Bond (n+1), fiberMean B (lift (singleCharge x 1) u)=0 := by
  intro B
  classical
  by_cases hB : Nonempty (BondFiber B)
  · obtain ⟨g⟩ := hB
    rcases bond_has_shape B g.1 g.2 with ⟨y,z,hyz,a,b,h⟩ | ⟨y,b,h⟩
    · subst B
      by_cases hxy:x=y
      · subst y
        rw [pairBond_mean_single x z hyz,hm z hyz,mul_zero]
      · by_cases hxz:x=z
        · subst z
          rw [pairBond_swap y x, pairBond_mean_single x y hxy,hm y hxy,mul_zero]
        · exact pairBond_mean_free y z x hyz (Ne.symm hxy) (Ne.symm hxz) a b _ (by simp [singleCharge]) u
    · subst B
      by_cases hxy:x=y
      · subst y
        rw [tailBond_mean_single,ht,mul_zero]
      · exact tailBond_mean_free y x (Ne.symm hxy) b _ (by simp [singleCharge]) u
  · letI : IsEmpty (BondFiber B) := not_nonempty_iff.mp hB
    simp [fiberMean]

def chargedSet (r : Fin n→ZMod 2) : Finset (Fin n) := univ.filter (fun i=>r i≠0)

@[simp] theorem mem_chargedSet (r : Fin n→ZMod 2) (i:Fin n) :
    i∈chargedSet r ↔ r i≠0 := by simp [chargedSet]

theorem charge_one_of_nonzero (a : ZMod 2) (h:a≠0) : a=1 := by
  rcases color_cases 0 a with he|he
  · exact (h he).elim
  · simpa using he

theorem all_bond_mean_many (r : Fin (n+1)→ZMod 2) (hr:3≤(chargedSet r).card)
    (u : Equiv.Perm (Fin (n+1))→ℂ) :
    ∀ B : Bond (n+1), fiberMean B (lift r u)=0 := by
  intro B
  classical
  by_cases hB : Nonempty (BondFiber B)
  · obtain ⟨g⟩ := hB
    rcases bond_has_shape B g.1 g.2 with ⟨x,y,hxy,a,b,h⟩ | ⟨y,b,h⟩
    · subst B
      have hnot : ¬chargedSet r⊆({x,y}:Finset _) := by
        intro hs
        have hn := card_le_card hs
        have h2 : ({x,y}:Finset (Fin (n+1))).card≤2 := by simp [hxy]
        omega
      obtain ⟨z,hz,hzy⟩ := not_subset.mp hnot
      simp only [mem_insert,mem_singleton,not_or] at hzy
      exact pairBond_mean_free x y z hxy (Ne.symm hzy.1) (Ne.symm hzy.2) a b r
        (charge_one_of_nonzero _ ((mem_chargedSet r z).mp hz)) u
    · subst B
      have hnot : ¬chargedSet r⊆({y}:Finset _) := by
        intro hs
        have hn := card_le_card hs
        simp at hn
        omega
      obtain ⟨z,hz,hyz⟩ := not_subset.mp hnot
      simp only [mem_singleton] at hyz
      exact tailBond_mean_free y z (Ne.symm hyz) b r
        (charge_one_of_nonzero _ ((mem_chargedSet r z).mp hz)) u
  · letI : IsEmpty (BondFiber B) := not_nonempty_iff.mp hB
    simp [fiberMean]

end
end Pancake
