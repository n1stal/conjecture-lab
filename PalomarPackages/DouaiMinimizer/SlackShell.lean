module
public import SharpSylvester
public import Mathlib.Data.Nat.GCD.Basic
@[expose] public section

namespace DouaiSharp
open Finset

def syl (i:ℕ):ℕ:=den i+1

theorem syl_pos (i:ℕ):0<syl i:=by simp [syl]
theorem syl_ge_two (i:ℕ):2≤syl i:=by unfold syl;have:=den_pos i;omega
theorem syl_dvd {i k:ℕ}(hi:i<k):syl i∣den k:=
  dvd_trans (dvd_mul_left _ (den i)) (den_dvd (show i+1≤k by omega))
theorem coef_mul (k i:ℕ)(hi:i<k):coef k i*syl i=den k:=
  Nat.div_mul_cancel (syl_dvd hi)
theorem coef_cross {k i j:ℕ}(hi:i<k)(hj:j<k)(hne:i≠j):syl i∣coef k j:=by
  apply (Nat.dvd_div_iff_mul_dvd (syl_dvd hj)).2
  rcases lt_or_gt_of_ne hne with hij|hji
  · have h1:syl i∣den j:=syl_dvd hij
    have h2:syl i*syl j∣den j*syl j:=Nat.mul_dvd_mul h1 (dvd_refl _)
    rw [mul_comm (syl i)] at h2
    exact dvd_trans h2 (by change den (j+1)∣den k;exact den_dvd (by omega))
  · have h1:syl j∣den i:=syl_dvd hji
    have h2:syl j*syl i∣den i*syl i:=Nat.mul_dvd_mul h1 (dvd_refl _)
    exact dvd_trans h2 (by change den (i+1)∣den k;exact den_dvd (by omega))

theorem coef_sumNat (k:ℕ):∑i∈range k,coef k i=den k-1:=by
  have hh:(∑i∈range k,(coef k i:ℝ))=(den k:ℝ)-1:=by
    calc
      _=∑i∈range k,(den k:ℝ)*term i:=by
        apply sum_congr rfl;intro i hi;exact coef_eq k i (mem_range.mp hi)
      _=(den k:ℝ)*pref term k:=by simp [pref,mul_sum]
      _=(den k:ℝ)-1:=by
        rw [term_pref]
        have h:0<(den k:ℝ):=by exact_mod_cast den_pos k
        field_simp
  have hden:0<den k:=den_pos k
  have hreal:((∑i∈range k,coef k i:ℕ):ℝ)=(den k-1:ℕ):=by
    push_cast
    rw [Nat.cast_sub (by omega : 1≤den k)]
    simpa using hh
  exact_mod_cast hreal

theorem coef_zmod_neg_one {k i:ℕ}(hi:i<k):
    (coef k i:ZMod (syl i))= -1:=by
  have H:(den k:ZMod (syl i))=0:=(ZMod.natCast_eq_zero_iff _ _).mpr (syl_dvd hi)
  have S:(∑j∈range k,(coef k j:ZMod (syl i)))= -1:=by
    rw [←Nat.cast_sum,coef_sumNat,Nat.cast_sub (by have:=den_pos k;omega : 1≤den k),H]
    simp
  rw [Finset.sum_eq_single i] at S
  · exact S
  · intro j hj hji
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (coef_cross hi (mem_range.mp hj) hji.symm)
  · intro h
    exact False.elim (h (mem_range.mpr hi))

def slackNum (k:ℕ)(z:ℕ→ℕ):ℕ:=∑i∈range k,coef k i*z i

theorem slack_congr {k i:ℕ}(hi:i<k)(z:ℕ→ℕ):
    (slackNum k z:ZMod (syl i))= -(z i:ZMod (syl i)):=by
  unfold slackNum
  push_cast
  rw [Finset.sum_eq_single i]
  · rw [coef_zmod_neg_one hi];ring
  · intro j hj hji
    rw [show (coef k j:ZMod (syl i))=0 from (ZMod.natCast_eq_zero_iff _ _).mpr
      (coef_cross hi (mem_range.mp hj) hji.symm),zero_mul]
  · intro h
    exact False.elim (h (mem_range.mpr hi))

/-- The Sylvester knapsack integer shell cannot have numerator H+1. -/
theorem slackNum_ne_over_one {k:ℕ}(hk:3≤k)(z:ℕ→ℕ):
    slackNum k z≠den k+1:=by
  intro h
  have hz(i:ℕ)(hi:i<k):syl i≤z i+1:=by
    have hh:=slack_congr hi z
    rw [h,Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr (syl_dvd hi),zero_add,Nat.cast_one] at hh
    have H:(z i+1:ℕ) ≡ 0 [MOD syl i]:=by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      rw [hh]
      simp
    exact Nat.le_of_dvd (by omega) (Nat.modEq_zero_iff_dvd.mp H)
  have hsum:(∑i∈range k,den k)≤(∑i∈range k,(coef k i*z i+coef k i)):=by
    apply sum_le_sum
    intro i hi
    have hh:=Nat.mul_le_mul_left (coef k i) (hz i (mem_range.mp hi))
    rw [coef_mul k i (mem_range.mp hi),mul_add,mul_one] at hh
    exact hh
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,coef_sumNat] at hsum
  change k*den k≤slackNum k z+(den k-1) at hsum
  rw [h] at hsum
  have hh:3*den k≤k*den k:=Nat.mul_le_mul_right _ hk
  have hn:0<den k:=den_pos k
  omega

theorem slack_inside {k:ℕ}(hk:3≤k)(z:ℕ→ℕ)(hz:slackNum k z<den k+2):
    slackNum k z≤den k:=by
  have:=slackNum_ne_over_one hk z
  omega

theorem slack_mod_residual {k i:ℕ}(hi:i<k)(z:ℕ→ℕ)(hz:slackNum k z≤den k):
    z i % syl i = (den k-slackNum k z)%syl i:=by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [Nat.cast_sub hz,(ZMod.natCast_eq_zero_iff _ _).mpr (syl_dvd hi),slack_congr hi z]
  ring

theorem slack_coord_bound {k i:ℕ}(hi:i<k)(z:ℕ→ℕ)(hz:slackNum k z≤den k):
    z i≤syl i:=by
  have h:=single_le_sum (s:=range k) (f:=fun j=>coef k j*z j) (fun _ _=>Nat.zero_le _) (mem_range.mpr hi)
  have hp:0<coef k i:=by
    have hh:=coef_mul k i hi
    have hp:=den_pos k
    by_contra! hn
    simp [show coef k i=0 by omega] at hh
    omega
  have hh:=coef_mul k i hi
  change coef k i*z i≤slackNum k z at h
  apply Nat.le_of_mul_le_mul_left _ hp
  exact h.trans (hz.trans_eq hh.symm)

theorem slack_coord_lt {k i:ℕ}(hi:i<k)(z:ℕ→ℕ)(hz:slackNum k z<den k):
    z i<syl i:=by
  have h:=slack_coord_bound hi z hz.le
  by_contra! hh
  have hEq:z i=syl i:=le_antisymm h hh
  have hsingle:=single_le_sum (s:=range k) (f:=fun j=>coef k j*z j) (fun _ _=>Nat.zero_le _) (mem_range.mpr hi)
  rw [hEq,coef_mul k i hi] at hsingle
  exact (not_lt_of_ge hsingle) hz

theorem slack_coord_le_residual {k i:ℕ}(hi:i<k)(z:ℕ→ℕ)(hz:slackNum k z<den k):
    z i≤den k-slackNum k z:=by
  have hm:=slack_mod_residual hi z hz.le
  rw [Nat.mod_eq_of_lt (slack_coord_lt hi z hz)] at hm
  rw [hm]
  exact Nat.mod_le _ _

theorem slack_boundary_corner {k:ℕ}(z:ℕ→ℕ)(hz:slackNum k z=den k):
    ∃ i<k,z i=syl i ∧ ∀j<k,j≠i→z j=0:=by
  have he:∃ i<k,0<z i:=by
    by_contra! h
    have zero:slackNum k z=0:=by
      unfold slackNum
      apply sum_eq_zero
      intro j hj
      simp [show z j=0 by have:=h j (mem_range.mp hj);omega]
    have:=den_pos k
    omega
  obtain ⟨i,hi,hiz⟩:=he
  have hd:syl i∣z i:=by
    have hm:=slack_mod_residual hi z hz.le
    rw [hz,Nat.sub_self,Nat.zero_mod] at hm
    exact Nat.dvd_of_mod_eq_zero hm
  have hEq:z i=syl i:=le_antisymm (slack_coord_bound hi z hz.le) (Nat.le_of_dvd hiz hd)
  refine ⟨i,hi,hEq,?_⟩
  intro j hj hji
  have hs:(∑l∈range k,coef k l*z l)=den k:=hz
  rw [←sum_erase_add _ _ (mem_range.mpr hi),hEq,coef_mul k i hi] at hs
  have hzero:(∑l∈(range k).erase i,coef k l*z l)=0:=by omega
  have hsingle:=single_le_sum (s:=(range k).erase i) (f:=fun l=>coef k l*z l)
    (fun _ _=>Nat.zero_le _) (mem_erase.mpr ⟨hji,mem_range.mpr hj⟩)
  rw [hzero] at hsingle
  have hp:0<coef k j:=by
    have hh:=coef_mul k j hj
    have hp:=den_pos k
    by_contra! hn
    simp [show coef k j=0 by omega] at hh
    omega
  nlinarith

theorem slack_corner_forcing {k:ℕ}(hk:3≤k)(Z:Type*)(slack:Z→ℕ→ℕ)
    (shell:∀v,slackNum k (slack v)<den k+2)
    (interiorTest:∀i<k,∃v,den k<slackNum k (slack v)+slack v i):
    ∀i<k,∃v,slack v i=syl i∧∀j<k,j≠i→slack v j=0:=by
  intro i hi
  obtain ⟨v,hv⟩:=interiorTest i hi
  have hbound:=slack_inside hk (slack v) (shell v)
  have eq:slackNum k (slack v)=den k:=by
    by_contra! h
    have hr:=slack_coord_le_residual hi (slack v) (lt_of_le_of_ne hbound h)
    omega
  obtain ⟨j,hj,hjz,hrest⟩:=slack_boundary_corner (slack v) eq
  have hji:j=i:=by
    by_contra! h
    have z:=hrest i hi h.symm
    omega
  subst j
  exact ⟨v,hjz,hrest⟩

#print axioms slack_corner_forcing
end DouaiSharp
