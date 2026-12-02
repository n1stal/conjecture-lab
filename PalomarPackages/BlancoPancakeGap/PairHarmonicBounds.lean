module

public import PositivePairElim

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem harmonic_nonneg (n:ℕ):0≤ harmonic n:=by unfold harmonic;positivity

theorem harmonic_mono:Monotone harmonic:=by
  intro m n h
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [harmonic_succ]
    have hp:0≤ 1/(n+ 1:ℝ):=by positivity
    linarith

theorem harmonic_ge_one {n:ℕ}(hn:0< n):1≤ harmonic n:=by
  have h:=harmonic_mono (show 1≤ n by omega)
  have h1:harmonic 1=1:=by norm_num [harmonic,Fin.sum_univ_succ]
  rwa [h1] at h

theorem harmonic_tail_le {n:ℕ}(hn:0< n)(k:ℕ):
    harmonic (n+ k)≤ harmonic n+(k:ℝ)/(n:ℝ):=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,harmonic_succ]
    have hpos:0<(n:ℝ):=by positivity
    have hpos':0<(n+ k+ 1:ℝ):=by positivity
    have hh:1/(n+ k+ 1:ℝ)≤ 1/(n:ℝ):=by apply (div_le_div_iff₀ hpos' hpos).mpr;linarith
    push_cast
    have he:((k:ℝ)+ 1)/(n:ℝ)=(k:ℝ)/(n:ℝ)+ 1/(n:ℝ):=by ring
    rw [he]
    linarith

theorem harmonic_double (n:ℕ)(hn:0< n):
    harmonic (2*n)≤ harmonic n+ 1:=by
  have h:=harmonic_tail_le hn n
  rw [two_mul]
  have hpos:(n:ℝ)≠0:=by positivity
  simpa [hpos] using h

theorem harmonic_128 : harmonic 128≤ 8:=by
  have h1:harmonic 1=1:=by norm_num [harmonic,Fin.sum_univ_succ]
  have h2:=harmonic_double 1 (by omega)
  have h4:=harmonic_double 2 (by omega)
  have h8:=harmonic_double 4 (by omega)
  have h16:=harmonic_double 8 (by omega)
  have h32:=harmonic_double 16 (by omega)
  have h64:=harmonic_double 32 (by omega)
  have h128:=harmonic_double 64 (by omega)
  norm_num at h2 h4 h8 h16 h32 h64 h128
  linarith

theorem harmonic_ratio_step (n:ℕ)(hn:0< n):
    harmonic (n+ 1)/(n+ 1:ℝ)≤ harmonic n/(n:ℝ):=by
  rw [harmonic_succ]
  have hp:(0:ℝ)< n:=by positivity
  have hq:0<(n+ 1:ℝ):=by positivity
  apply (div_le_div_iff₀ hq hp).mpr
  have h1:=harmonic_ge_one hn
  have hh:(n:ℝ)/(n+ 1:ℝ)≤ 1:=by apply (div_le_iff₀ hq).mpr;linarith
  have h2:(1/(n+ 1:ℝ))*(n:ℝ)=(n:ℝ)/(n+ 1:ℝ):=by ring
  rw [add_mul,h2]
  nlinarith

theorem harmonic_ratio_mono {m n:ℕ}(hm:0< m)(hmn:m≤ n):
    harmonic n/(n:ℝ)≤ harmonic m/(m:ℝ):=by
  induction n,hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    simpa [Nat.cast_succ] using (harmonic_ratio_step n (by omega)).trans ih

theorem harmonic_ratio_128 {n:ℕ}(hn:128≤ n):
    harmonic n/(n:ℝ)≤(8/128:ℝ):=by
  have h:=harmonic_ratio_mono (by omega : 0< 128) hn
  exact h.trans (div_le_div_of_nonneg_right harmonic_128 (by norm_num))

theorem harmonic_range (n:ℕ):
    harmonic n=∑ i∈range n,1/(i+ 1:ℝ):=by
  unfold harmonic
  exact Fin.sum_univ_eq_sum_range (fun i:ℕ=>1/(i+1:ℝ)) n

theorem sum_recip_gap {n:ℕ}(_hn:3≤ n):
    ∑d∈Ico 3 n,1/((d-2:ℕ):ℝ)=harmonic (n-3):=by
  rw [harmonic_range,Finset.sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  rw [show 3+ i-2=i+ 1 by omega,Nat.cast_add,Nat.cast_one]

theorem sum_nat_recip {n:ℕ}(hn:2≤ n):
    ∑d∈Ico 2 n,1/(d:ℝ)≤ harmonic n:=by
  rw [harmonic_range]
  have he:∑d∈Ico 2 n,1/(d:ℝ)=∑i∈Ico 1 (n-1),1/(i+ 1:ℝ):=by
    exact shifted_cross_sum hn (fun d=>1/(d:ℝ)) |>.trans (by simp [Nat.cast_add])
  rw [he]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    have hh:=mem_Ico.mp hi
    exact mem_range.mpr (by omega)
  · intro i _ _
    positivity

theorem center_term_bound (e q Q:ℝ)(he:0≤ e)(hq:0≤ q)(hqq:q≤ Q)(hQ:Q< 1):
    e/(1+ e)-q/(1-Q)≤(e-q)/(1+ e-q):=by
  have hp:0< 1+ e:=by linarith
  have hp':0< 1+ e-q:=by linarith
  have hden:0< 1-Q:=by linarith
  have hprod:1-Q≤(1+ e)*(1+ e-q):=by nlinarith
  have hh:q/((1+ e)*(1+ e-q))≤ q/(1-Q):=by
    exact div_le_div_of_nonneg_left hq hden hprod
  have heq:e/(1+ e)-(e-q)/(1+ e-q)=q/((1+ e)*(1+ e-q)):=by
    field_simp
    ring
  linarith

theorem center_total_bound {n:ℕ}(hn:2≤ n)(c e bonus Q:ℝ)(he:0≤ e)(hQ:Q< 1)
    (h0:∀d∈Ico 2 n,0≤ gapQ n c e bonus d)
    (hq:∀d∈Ico 2 n,gapQ n c e bonus d≤ Q):
    bonus-c+((n-1:ℕ):ℝ)*e/(1+ e)-
      (∑d∈Ico 2 n,gapQ n c e bonus d)/(1-Q)≤
      e-c+ bonus+∑d∈Ico 2 n,(e-gapQ n c e bonus d)/(1+ e-gapQ n c e bonus d):=by
  have hs:(∑d∈Ico 2 n,(e/(1+ e)-gapQ n c e bonus d/(1-Q)))≤
      ∑d∈Ico 2 n,(e-gapQ n c e bonus d)/(1+ e-gapQ n c e bonus d):=by
    apply sum_le_sum
    intro d hd
    exact center_term_bound e _ Q he (h0 d hd) (hq d hd) hQ
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,←sum_div] at hs
  have hsmall:e/(1+ e)≤ e:=by
    apply (div_le_iff₀ (by linarith : 0< 1+ e)).mpr
    nlinarith
  have hcast:((n-1:ℕ):ℝ)=((n-2:ℕ):ℝ)+ 1:=by exact_mod_cast (show n-1=n-2+ 1 by omega)
  rw [hcast]
  have heq:(((n-2:ℕ):ℝ)+1)*e/(1+e)=((n-2:ℕ):ℝ)*(e/(1+e))+e/(1+e):=by ring
  rw [heq]
  linarith only [hs,hsmall]

#print axioms harmonic_ratio_128
#print axioms center_total_bound
end
end Pancake
