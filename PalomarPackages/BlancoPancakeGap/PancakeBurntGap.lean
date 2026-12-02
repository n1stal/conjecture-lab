module

public import PancakeDoubleGap
public import NaturalRatio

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

/-- Any below-one two-charge eigenvector is orthogonal to every bond,
so the all-bond amplification excludes any below-natural eigenvalue. -/
theorem double_sector_bound (x y:Fin (n+1)) (hxy:x≠y)
    (hsmall:∀ f:Deck 2 n→ℂ,deckMean f=0→beta2 n*deckNorm f≤deckEnergy f)
    (hratio:(n:ℝ)*beta2 (n+1)≤(n+1:ℝ)*beta2 n)
    (hbeta:beta2 (n+1)<1) (hn:0<n) :
    ∀ u:Perm (n+1)→ℂ,beta2 (n+1)*posNorm u≤posEnergy (doubleCharge x y) u := by
  apply sector_bound_of_eigen
  intro lam u hu he
  by_contra hbad
  have hl : lam<beta2 (n+1) := lt_of_not_ge hbad
  have horth := double_low_orth x y hxy u lam (lt_trans hl hbeta) he
  have hmeans := all_bond_mean_double x y hxy u horth
  have hh := all_bond_amplification_deck (lift (doubleCharge x y) u) (beta2 n) hsmall hmeans
  rw [deckNorm_lift,deckEnergy_lift,posEnergy_eigen _ _ lam he] at hh
  have hnrm := posNorm_pos hu
  have hpw : (0:ℝ)<(2:ℝ)^(n+1) := by positivity
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hlt : (n:ℝ)*lam<(n:ℝ)*beta2 (n+1) := mul_lt_mul_of_pos_left hl hn'
  have hr : (n:ℝ)*lam<(n+1:ℝ)*beta2 n := lt_of_lt_of_le hlt hratio
  have hc := mul_lt_mul_of_pos_right hr (mul_pos hpw hnrm)
  push_cast at hh
  nlinarith

theorem many_sector_bound (r:Fin (n+1)→ZMod 2) (hr:3≤(chargedSet r).card)
    (hsmall:∀ f:Deck 2 n→ℂ,deckMean f=0→beta2 n*deckNorm f≤deckEnergy f)
    (hratio:(n:ℝ)*beta2 (n+1)≤(n+1:ℝ)*beta2 n) (hn:0<n)
    (u:Perm (n+1)→ℂ) :
    beta2 (n+1)*posNorm u≤posEnergy r u := by
  have hmeans := all_bond_mean_many r hr u
  have hh := all_bond_amplification_deck (lift r u) (beta2 n) hsmall hmeans
  rw [deckNorm_lift,deckEnergy_lift] at hh
  have hN : 0≤posNorm u := by
    rw [posNorm_eq_normSq]
    exact sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
  have hP : 0<(2:ℝ)^(n+1) := by positivity
  have hnn : 0<(n:ℝ):=by exact_mod_cast hn
  have hC := mul_le_mul_of_nonneg_right hratio (mul_nonneg hP.le hN)
  push_cast at hh
  by_contra hbad
  have he : posEnergy r u<beta2 (n+1)*posNorm u := lt_of_not_ge hbad
  have he' := mul_lt_mul_of_pos_left he (mul_pos hnn hP)
  nlinarith

theorem chargedSet_empty (r:Fin n→ZMod 2) (hr:(chargedSet r).card=0) : r=0 := by
  have hempty := card_eq_zero.mp hr
  funext i
  by_contra hi
  have hm := (mem_chargedSet r i).mpr (show r i≠0 from hi)
  rw [hempty] at hm
  simp at hm

theorem chargedSet_single (r:Fin n→ZMod 2) (hr:(chargedSet r).card=1) :
    ∃ x:Fin n,r=singleCharge x 1 := by
  obtain ⟨x,hx⟩:=card_eq_one.mp hr
  refine ⟨x,?_⟩
  funext i
  by_cases hi:i=x
  · subst i
    have hm : x∈chargedSet r := by rw [hx]; simp
    have h := charge_one_of_nonzero _ ((mem_chargedSet r x).mp hm)
    simp [singleCharge,h]
  · have hm : i∉chargedSet r := by rw [hx]; simp [hi]
    have h : r i=0 := by
      by_contra hz
      exact hm ((mem_chargedSet r i).mpr hz)
    simp [singleCharge,hi,h]

theorem chargedSet_double (r:Fin n→ZMod 2) (hr:(chargedSet r).card=2) :
    ∃ x y:Fin n,x≠y∧r=doubleCharge x y := by
  obtain ⟨x,y,hxy,hxySet⟩:=card_eq_two.mp hr
  refine ⟨x,y,hxy,?_⟩
  funext i
  by_cases hix:i=x
  · subst i
    have hm : x∈chargedSet r := by rw [hxySet]; simp
    rw [doubleCharge_left x y hxy]
    exact charge_one_of_nonzero _ ((mem_chargedSet r x).mp hm)
  · by_cases hiy:i=y
    · subst i
      have hm : y∈chargedSet r := by rw [hxySet]; simp
      rw [doubleCharge_right x y hxy]
      exact charge_one_of_nonzero _ ((mem_chargedSet r y).mp hm)
    · have hm : i∉chargedSet r := by rw [hxySet]; simp [hix,hiy]
      have h : r i=0 := by
        by_contra he
        exact hm ((mem_chargedSet r i).mpr he)
      simp [doubleCharge,singleCharge,hix,hiy,h]

theorem beta2_one : beta2 1=2 := by
  obtain ⟨v,hN,hE⟩:=beta2_attains (n:=1) (by decide)
  have hMat : naturalMat (-1) v=fun i=>(2:ℂ)*v i := by
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    simp [naturalMat,Fintype.sum_unique]
    ring
  unfold naturalEnergy at hE
  rw [hMat] at hE
  have h : (∑ i:Fin 1,conj (v i)*((2:ℂ)*v i)) = (2:ℂ)*∑ i:Fin 1,conj (v i)*v i := by
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [h,Complex.mul_re] at hE
  have hR : (2:ℂ).re=2 := by norm_num
  have hI : (2:ℂ).im=0 := by norm_num
  rw [hR,hI,zero_mul,sub_zero] at hE
  change (∑ i:Fin 1,conj (v i)*v i).re=1 at hN
  rw [hN,mul_one] at hE
  exact hE.symm

theorem burnt_one_lower (f:Deck 2 1→ℂ) (hf:deckMean f=0) :
    beta2 1*deckNorm f≤deckEnergy f := by
  apply deck_bound_of_sector_bound _ _ f hf
  intro r u hu
  have hsum : (∑ p:Perm 1,u p)=u 1 := by
    exact Fintype.sum_eq_single 1 (fun p hp=>False.elim (hp (Subsingleton.elim p 1)))
  by_cases hr:r=0
  · have hm := hu.resolve_left (fun he=>he hr)
    rw [hsum] at hm
    have he : u=0 := by
      funext p
      have hp:p=1:=Subsingleton.elim _ _
      subst p
      exact hm
    subst u
    simp [posNorm,posEnergy,posInner,sectorLap]
  · have hr1 : r 0=1 := by
      apply charge_one_of_nonzero
      intro h
      apply hr
      funext i
      have hi:i=0:=Subsingleton.elim _ _
      subst i
      exact h
    have he : sectorLap r u=fun p=>(2:ℝ)*u p := by
      funext p
      unfold sectorLap chargeSum
      simp [Fintype.sum_unique,hr1]
      have hp : p.trans (reversePerm (0:Fin 1))=p:=Subsingleton.elim _ _
      rw [hp]
      ring
    rw [posEnergy_eigen r u 2 he,beta2_one]

/-- Complete signed pancake lower gap for every nonempty size, in the
actual full deck model and without representation-theoretic assumptions. -/
theorem burnt_gap_lower (n:ℕ) (hn:0<n) :
    ∀ f:Deck 2 n→ℂ,deckMean f=0→beta2 n*deckNorm f≤deckEnergy f := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0:n=0
      · subst n
        exact burnt_one_lower
      · have hn':0<n := Nat.pos_of_ne_zero hn0
        have hbeta : beta2 (n+1)<1:=beta2_lt_one (by omega)
        have hratio : (n:ℝ)*beta2 (n+1)≤(n+1:ℝ)*beta2 n := by
          by_cases h:n=1
          · subst n
            rw [beta2_one]
            have h2 := beta2_lt_one (n:=2) (by decide)
            norm_num at *
            linarith
          · have h2:3≤n+1:=by omega
            have ht := beta2_ratio_compare h2
            have hp : (0:ℝ)<n:=by exact_mod_cast hn'
            have he : (n+1:ℕ)-1=n:=by omega
            rw [he] at ht
            have ht' : beta2 (n+1) ≤ ((n:ℝ)+1)*beta2 n/(n:ℝ) := by
              push_cast at ht
              convert ht using 1 <;> ring
            have hm := (le_div_iff₀ hp).mp ht'
            simpa [mul_comm,mul_left_comm,mul_assoc] using hm
        intro f hf
        apply deck_bound_of_sector_bound _ _ f hf
        intro r u hu
        by_cases hr:r=0
        · subst r
          have hz := hu.resolve_left (by simp)
          have h := unsigned_gap_all (n+1) u hz
          rw [unsignedEnergy_eq (m:=2)] at h
          have hN : 0≤posNorm u := by rw [posNorm_eq_normSq]; exact sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
          exact le_trans (by nlinarith) h
        · have hpos : 0<(chargedSet r).card:=by
            by_contra he
            exact hr (chargedSet_empty r (by omega))
          by_cases h1:(chargedSet r).card=1
          · obtain ⟨x,hx⟩:=chargedSet_single r h1
            subst r
            exact single_sector_bound x (ih hn') hratio hn' u
          · by_cases h2:(chargedSet r).card=2
            · obtain ⟨x,y,hxy,he⟩:=chargedSet_double r h2
              subst r
              exact double_sector_bound x y hxy (ih hn') hratio hbeta hn' u
            · exact many_sector_bound r (by omega) (ih hn') hratio hn' u

end
end Pancake
