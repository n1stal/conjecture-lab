module

public import FiveAnyAbs
public import FiveSafeTable
public import PancakeFiveLargeScalar

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators
open Finset
noncomputable section

def absHardBound (n:ℕ):Prop:=
  ∀r:Fin n→ZMod 5,hardCharge r→∀v:Perm n→ℝ,beta5 n*absPosNorm v≤absPosEnergy r v

theorem five_many_small_ratio (n:ℕ) (hn:10≤n) (hN:n≤16):
    ((n:ℝ)-1)*((betaUpperN n:ℝ)/100000000)≤(n:ℝ)*((betaSafeN (n-1):ℝ)/100000000):=
  safe_many_ratio n hn hN

theorem absHard_step_of_tables (n:ℕ) (hn:16≤n) (hN:n≤29) (ih:absHardBound n)
    (hA:(betaSafeN n:ℝ)/100000000≤beta5 n)
    (hG:∀v:PairState n→ℝ,((gammaLowerN n:ℝ)/100000000)*pairNorm v≤pairEnergy b5 v):
    absHardBound (n+1):=by
  let A:ℝ:=(betaSafeN n:ℝ)/100000000
  let G:ℝ:=min A ((gammaLowerN n:ℝ)/100000000)
  have hGA:G≤A:=min_le_left _ _
  have hG1:G≤1:=le_trans hGA (hA.trans (beta5_lt_one n (by omega)).le)
  have hHard:∀r:Fin n→ZMod 5,hardCharge r→∀v:Perm n→ℝ,A*absPosNorm v≤absPosEnergy r v:=by
    intro r hr v
    exact le_trans (mul_le_mul_of_nonneg_right hA (sum_nonneg fun _ _=>sq_nonneg _)) (ih r hr v)
  have hPair:∀v:PairState n→ℝ,G*pairNorm v≤pairEnergy b5 v:=by
    intro v
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sum_nonneg fun _ _=>sq_nonneg _)) (hG v)
  have hAny:=five_any_abs_bound (by omega:2≤n) A G hGA hG1 hPair hHard
  have hu:=beta5_upper_table (n+1) (by omega) (by omega)
  have hr:=safe_five_ratio (n:=n+1) (by omega) (by omega)
  have hratio:(n:ℝ)*beta5 (n+1)≤(n+1:ℝ)*A-4*(A-G):=by
    have hsub:(n+1:ℕ)-1=n:=by omega
    rw[hsub] at hr
    push_cast at hr
    have hr' : (n:ℝ)*((betaUpperN (n+1):ℝ)/100000000)<((n:ℝ)+1-4)*A+4*G:=by
      simpa [A,G] using hr
    have hnn:0≤(n:ℝ):=by positivity
    nlinarith [hr',mul_le_mul_of_nonneg_left hu.le hnn]
  intro r hr v
  by_cases hq:chargeCount r≤4
  · exact abs_bond_step r hr hq A G _ hGA (by omega) hHard hAny hratio v
  · exact abs_bond_step_many r (by omega) A _ (by omega) hHard (by linarith) v

theorem absHard_step_large (n:ℕ) (hn:30≤n) (ih:absHardBound n)
    (hG:∀v:PairState n→ℝ,(161/200:ℝ)*pairNorm v≤pairEnergy b5 v):
    absHardBound (n+1):=by
  let A:ℝ:=1-(87/100:ℝ)/(n+1:ℝ)
  let G:ℝ:=161/200
  have hA:A≤beta5 n:=by
    have hh:=five_large_endpoints (n:=n+1) (by omega)
    have he:(n+1:ℕ)-1=n:=by omega
    rw[he] at hh
    simpa [A,beta5] using hh
  have hp:0<(n+1:ℝ):=by positivity
  have hnR:(30:ℝ)≤n:=by exact_mod_cast hn
  have hGA:G≤A:=by
    unfold A G
    have h:(87/100:ℝ)/(n+1:ℝ)≤1/10:=by
      apply (div_le_iff₀ hp).2
      linarith
    linarith
  have hHard:∀r:Fin n→ZMod 5,hardCharge r→∀v:Perm n→ℝ,A*absPosNorm v≤absPosEnergy r v:=by
    intro r hr v
    exact le_trans (mul_le_mul_of_nonneg_right hA (sum_nonneg fun _ _=>sq_nonneg _)) (ih r hr v)
  have hAny:=five_any_abs_bound (by omega:2≤n) A G hGA (by norm_num [G]) hG hHard
  have hu:=beta5_upper_tail (n+1) (by omega)
  have hratio:(n:ℝ)*beta5 (n+1)≤(n+1:ℝ)*A-4*(A-G):=by
    have hnn:0≤(n:ℝ):=by positivity
    have h1:=mul_le_mul_of_nonneg_left hu.le hnn
    push_cast at h1
    have h2:(n:ℝ)*(1-(13/20:ℝ)/(n+1:ℝ))≤(n+1:ℝ)*A-4*(A-G):=by
      unfold A G
      field_simp [hp.ne']
      nlinarith
    exact h1.trans h2
  intro r hr v
  by_cases hq:chargeCount r≤4
  · exact abs_bond_step r hr hq A G _ hGA (by omega) hHard hAny hratio v
  · exact abs_bond_step_many r (by omega) A _ (by omega) hHard (by linarith) v

theorem absHard_global (h9:absHardBound 9)
    (hSmall:∀n:ℕ,10≤n→n≤16→∀r:Fin n→ZMod 5,hardCharge r→chargeCount r≤4→∀v:Perm n→ℝ,
      beta5 n*absPosNorm v≤absPosEnergy r v)
    (hLower:∀n:ℕ,9≤n→n≤29→(betaSafeN n:ℝ)/100000000≤beta5 n)
    (hGamma:∀n:ℕ,16≤n→n≤29→∀v:PairState n→ℝ,
      ((gammaLowerN n:ℝ)/100000000)*pairNorm v≤pairEnergy b5 v)
    (hGammaLarge:∀n:ℕ,30≤n→∀v:PairState n→ℝ,(161/200:ℝ)*pairNorm v≤pairEnergy b5 v):
    ∀n:ℕ,9≤n→absHardBound n:=by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact h9
  | succ n hn ih =>
    by_cases h16:n+1≤16
    · intro r hr v
      by_cases hq:chargeCount r≤4
      · exact hSmall (n+1) (by omega) h16 r hr hq v
      · let A:ℝ:=(betaSafeN n:ℝ)/100000000
        have hA:A≤beta5 n:=hLower n hn (by omega)
        have hHard:∀s:Fin n→ZMod 5,hardCharge s→∀u:Perm n→ℝ,A*absPosNorm u≤absPosEnergy s u:=by
          intro s hs u
          exact le_trans (mul_le_mul_of_nonneg_right hA (sum_nonneg fun _ _=>sq_nonneg _)) (ih s hs u)
        have hratio:=five_many_small_ratio (n+1) (by omega) h16
        have hsub:(n+1:ℕ)-1=n:=by omega
        rw[hsub] at hratio
        push_cast at hratio
        have hu:=beta5_upper_table (n+1) (by omega) (by omega)
        have hn0:0≤(n:ℝ):=by positivity
        have hR:(n:ℝ)*beta5 (n+1)≤(n+1:ℝ)*A:=by
          have hr' :(n:ℝ)*((betaUpperN (n+1):ℝ)/100000000)≤(n+1:ℝ)*A:=by simpa[A] using hratio
          exact (mul_le_mul_of_nonneg_left hu.le hn0).trans hr'
        exact abs_bond_step_many r (by omega) A _ (by omega) hHard hR v
    · by_cases h30:n+1≤30
      · exact absHard_step_of_tables n (by omega) (by omega) ih (hLower n hn (by omega))
          (hGamma n (by omega) (by omega))
      · exact absHard_step_large n (by omega) ih (hGammaLarge n (by omega))

end
end Pancake
