module

public import PairHarmonicBounds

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
set_option maxHeartbeats 1500000

def eps3 (n:ℕ):ℝ := 1/(4*(n:ℝ))
def q3 (n d:ℕ):ℝ := gapQ n (1/2) (eps3 n) 1 d

theorem eps3_pos {n:ℕ}(hn:0< n):0< eps3 n:=by unfold eps3;positivity

theorem t3_nonneg {n d:ℕ}(hn:0< n)(hd:2≤ d):0≤ gapT (1/2) (eps3 n) d:=by
  have hd':(2:ℝ)≤ d:=by exact_mod_cast hd
  unfold gapT
  linarith [eps3_pos hn]

theorem D3_ge {n d:ℕ}(hn:0< n)(hd:2≤ d):3/2≤ gapD n (1/2) (eps3 n) 1 d:=by
  have ht:=t3_nonneg hn hd
  have hf:0≤((n-d-1:ℕ):ℝ)*gapT (1/2) (eps3 n) d/(1+ gapT (1/2) (eps3 n) d):=by positivity
  unfold gapD
  linarith

theorem q3_bounds {n d:ℕ}(hn:0< n)(hd:2≤ d):0≤ q3 n d ∧ q3 n d≤ 1/6:=by
  have hD:=D3_ge hn hd
  have hp:0< gapD n (1/2) (eps3 n) 1 d:=by linarith
  unfold q3 gapQ
  constructor
  · positivity
  · apply (div_le_iff₀ hp).mpr
    linarith

theorem den3_lower {n d:ℕ}(hn:0< n)(hd:3≤ d)(hdn:d< n):
    ((n:ℝ)-(d:ℝ)/2)*(1-2/(d:ℝ))≤ gapD n (1/2) (eps3 n) 1 d:=by
  let t:=gapT (1/2) (eps3 n) d
  have ht:0≤ t:=t3_nonneg hn (by omega)
  have hd3:(3:ℝ)≤ d:=by exact_mod_cast hd
  have hp:0<(d:ℝ):=by positivity
  have ht0:(d:ℝ)/2-1≤ t:=by unfold t gapT;linarith [eps3_pos hn]
  have hfrac:((d:ℝ)-2)/(d:ℝ)≤ t/(1+ t):=by
    apply (div_le_div_iff₀ hp (by linarith : 0< 1+ t)).mpr
    nlinarith only [ht0]
  have hnon:0≤((n-d-1:ℕ):ℝ):=by positivity
  have hm:=mul_le_mul_of_nonneg_left hfrac hnon
  have hcast:((n-d-1:ℕ):ℝ)=(n:ℝ)-(d:ℝ)-1:=by
    rw [Nat.cast_sub (by omega : 1≤ n-d),Nat.cast_sub (by omega : d≤ n),Nat.cast_one]
  have hb:((n:ℝ)-(d:ℝ)/2)*(1-2/(d:ℝ))≤
      (d:ℝ)/2-1+ 3/2+((n-d-1:ℕ):ℝ)*((d:ℝ)-2)/(d:ℝ):=by
    rw [hcast]
    apply (le_of_sub_nonneg)
    have he:((d:ℝ)/2-1+ 3/2+((n:ℝ)-(d:ℝ)-1)*((d:ℝ)-2)/(d:ℝ))-
        ((n:ℝ)-(d:ℝ)/2)*(1-2/(d:ℝ))=1/2+ 2/(d:ℝ):=by field_simp;ring
    rw [he]
    positivity
  change _ ≤ t+ 1+ 1/2+((n-d-1:ℕ):ℝ)*t/(1+ t)
  have hmul:((n-d-1:ℕ):ℝ)*((d:ℝ)-2)/(d:ℝ)≤
      ((n-d-1:ℕ):ℝ)*t/(1+ t):=by simpa [mul_div_assoc] using hm
  linarith

theorem q3_tail_term {n d:ℕ}(hn:0< n)(hd:3≤ d)(hdn:d< n):
    q3 n d≤((n:ℝ)+(d:ℝ))/(4*(n:ℝ)^2)+ 1/((n:ℝ)+ 1)/((d:ℝ)-2):=by
  let A:ℝ:=(n:ℝ)-(d:ℝ)/2
  have hnR:0<(n:ℝ):=by positivity
  have hdR:0<(d:ℝ):=by positivity
  have hd3:(3:ℝ)≤ d:=by exact_mod_cast hd
  have hdlt:(d:ℝ)+ 1≤ n:=by exact_mod_cast hdn
  have hA:0< A:=by unfold A;linarith
  have hB:0< 1-2/(d:ℝ):=by
    have h:2/(d:ℝ)< 1:=by apply (div_lt_iff₀ hdR).mpr;linarith
    linarith
  have hD:0< gapD n (1/2) (eps3 n) 1 d:=by linarith [D3_ge hn (by omega : 2≤ d)]
  have hq:q3 n d≤(1/4:ℝ)/(A*(1-2/(d:ℝ))):=by
    unfold q3 gapQ
    have h:=div_le_div_of_nonneg_left (by norm_num :0≤(1/4:ℝ))
      (mul_pos hA hB) (den3_lower hn hd hdn)
    convert h using 1; ring
  have hEq:(1/4:ℝ)/(A*(1-2/(d:ℝ)))=1/(4*A)+ 1/(2*((d:ℝ)-2)*A):=by
    have hneq:((d:ℝ)-2)≠0:=by linarith
    field_simp
    ring
  rw [hEq] at hq
  have hsec:1/(4*A)≤((n:ℝ)+(d:ℝ))/(4*(n:ℝ)^2):=by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    unfold A
    have hmul:0≤(d:ℝ)*((n:ℝ)-(d:ℝ)):=mul_nonneg hdR.le (by linarith)
    nlinarith only [hmul]
  have hsecond:1/(2*((d:ℝ)-2)*A)≤ 1/((n:ℝ)+ 1)/((d:ℝ)-2):=by
    have hp:0<(d:ℝ)-2:=by linarith
    have hdata:(n:ℝ)+ 1≤ 2*A:=by unfold A;linarith
    have hmul:((n:ℝ)+ 1)*((d:ℝ)-2)≤ 2*((d:ℝ)-2)*A:=by nlinarith [mul_le_mul_of_nonneg_right hdata hp.le]
    rw [div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hmul
  linarith

theorem q3_first_sum_bound {n:ℕ}(hn:0< n):
    ∑d∈Ico 3 n,((n:ℝ)+(d:ℝ))/(4*(n:ℝ)^2)≤ 3/8:=by
  have hsub:Ico 3 n⊆range n:=by intro i hi;exact mem_range.mpr (mem_Ico.mp hi).2
  have hle:(∑d∈Ico 3 n,((n:ℝ)+(d:ℝ))/(4*(n:ℝ)^2))≤
      ∑d∈range n,((n:ℝ)+(d:ℝ))/(4*(n:ℝ)^2):=
    sum_le_sum_of_subset_of_nonneg hsub (by intro d _ _;positivity)
  apply hle.trans
  have hW:=weightSum_eq n
  unfold weightSum at hW
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>(i:ℝ)+ 1) n] at hW
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,mul_one] at hW
  rw [←sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
  apply (div_le_iff₀ (by positivity :0< 4*(n:ℝ)^2)).mpr
  nlinarith only [hW,show 0≤(n:ℝ) by positivity]

theorem q3_sum_bound {n:ℕ}(hn:128≤ n):
    ∑d∈Ico 2 n,q3 n d≤ 1/6+ 3/8+ 1/16:=by
  have he:Ico 2 n=insert 2 (Ico 3 n):=by ext d;simp;omega
  rw [he,sum_insert (by simp)]
  have h2: q3 n 2≤ 1/6:=(q3_bounds (by omega) (by omega)).2
  have ht:(∑d∈Ico 3 n,q3 n d)≤
      ∑d∈Ico 3 n,(((n:ℝ)+(d:ℝ))/(4*(n:ℝ)^2)+ 1/((n:ℝ)+ 1)/((d:ℝ)-2)):=by
    apply sum_le_sum
    intro d hd
    exact q3_tail_term (by omega) (mem_Ico.mp hd).1 (mem_Ico.mp hd).2
  rw [sum_add_distrib] at ht
  have hsecond:(∑d∈Ico 3 n,1/((n:ℝ)+ 1)/((d:ℝ)-2))=
      harmonic (n-3)/((n:ℝ)+ 1):=by
    have heq (d:ℕ)(hd:d∈Ico 3 n):1/((n:ℝ)+ 1)/((d:ℝ)-2)=
        (1/((d-2:ℕ):ℝ))/((n:ℝ)+ 1):=by
      rw [Nat.cast_sub (by have h:=mem_Ico.mp hd;omega),Nat.cast_ofNat]
      ring
    rw [sum_congr rfl heq,←sum_div,sum_recip_gap (by omega)]
  rw [hsecond] at ht
  have hH: harmonic (n-3)/((n:ℝ)+ 1)≤ 1/16:=by
    have hh:=harmonic_ratio_128 hn
    have hmono:=harmonic_mono (show n-3≤ n by omega)
    have hnon:=harmonic_nonneg (n-3)
    have hnR:0<(n:ℝ):=by positivity
    calc
      _≤ harmonic (n-3)/(n:ℝ):=div_le_div_of_nonneg_left hnon hnR (by linarith)
      _≤ harmonic n/(n:ℝ):=div_le_div_of_nonneg_right hmono hnR.le
      _≤_:=by convert hh using 1;norm_num
  linarith [q3_first_sum_bound (show 0< n by omega)]

theorem center3_large {n:ℕ}(hn:128≤ n):
    0≤ eps3 n-1/2+ 1+∑d∈Ico 2 n,(eps3 n-q3 n d)/(1+ eps3 n-q3 n d):=by
  have hb:=center_total_bound (by omega : 2≤ n) (1/2) (eps3 n) 1 (1/6)
    (eps3_pos (by omega)).le (by norm_num)
    (fun d hd=>(q3_bounds (by omega) (mem_Ico.mp hd).1).1)
    (fun d hd=>(q3_bounds (by omega) (mem_Ico.mp hd).1).2)
  change (1:ℝ)-1/2+((n-1:ℕ):ℝ)*eps3 n/(1+ eps3 n)-
    (∑d∈Ico 2 n,q3 n d)/(1-1/6)≤
      eps3 n-1/2+ 1+∑d∈Ico 2 n,(eps3 n-q3 n d)/(1+ eps3 n-q3 n d) at hb
  have hN:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw [Nat.cast_sub (by omega : 1≤ n),Nat.cast_one]
  have he:((n-1:ℕ):ℝ)*eps3 n/(1+ eps3 n)=((n:ℝ)-1)/(4*(n:ℝ)+ 1):=by
    rw [hN];unfold eps3
    have hnR:(n:ℝ)≠0:=by positivity
    field_simp
  rw [he] at hb
  have hfrac:(127/513:ℝ)≤((n:ℝ)-1)/(4*(n:ℝ)+ 1):=by
    have hnr:(128:ℝ)≤ n:=by exact_mod_cast hn
    apply (div_le_div_iff₀ (by norm_num :0<(513:ℝ)) (by positivity)).mpr
    linarith
  have hs:=q3_sum_bound hn
  have hh:(∑d∈Ico 2 n,q3 n d)/(1-1/6)≤(1/6+ 3/8+ 1/16)/(1-1/6):=
    div_le_div_of_nonneg_right hs (by norm_num)
  norm_num at hh hfrac hb ⊢
  linarith

#print axioms center3_large
end
end Pancake
