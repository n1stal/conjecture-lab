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

def eps5 (n:ℕ):ℝ:=13/(20*(n:ℝ))
def q5 (n d:ℕ):ℝ:=gapQ n (31/100) (eps5 n) 0 d
def q5Const:ℝ := (31/100:ℝ)^2/(69/100-1/128)

theorem eps5_pos {n:ℕ}(hn:0< n):0< eps5 n:=by unfold eps5;positivity

theorem t5_nonneg {n d:ℕ}(hn:0< n)(hd:2≤ d):
    19/50≤ gapT (31/100) (eps5 n) d:=by
  have h:(2:ℝ)≤ d:=by exact_mod_cast hd
  unfold gapT
  linarith [eps5_pos hn]

theorem D5_ge {n d:ℕ}(hn:0< n)(hd:2≤ d):
    69/100≤ gapD n (31/100) (eps5 n) 0 d:=by
  have ht:=t5_nonneg hn hd
  have hp:0≤((n-d-1:ℕ):ℝ)*gapT (31/100) (eps5 n) d/
      (1+ gapT (31/100) (eps5 n) d):=by positivity
  unfold gapD
  linarith

theorem q5_bounds {n d:ℕ}(hn:0< n)(hd:2≤ d):0≤ q5 n d ∧ q5 n d≤ 1/5:=by
  have hD:=D5_ge hn hd
  have hp:0< gapD n (31/100) (eps5 n) 0 d:=by linarith
  unfold q5 gapQ
  constructor
  · positivity
  · apply (div_le_iff₀ hp).mpr
    linarith

theorem den5_lower {n d:ℕ}(hn:128≤ n)(hd:2≤ d)(hdn:d< n):
    ((69/100:ℝ)*(n:ℝ)-1)*(((69/100:ℝ)*(d:ℝ)-1)/((69/100:ℝ)*(d:ℝ)))≤
      gapD n (31/100) (eps5 n) 0 d:=by
  let t:=gapT (31/100) (eps5 n) d
  let a:ℝ:=69/100
  have ht:0≤ t:=by linarith [t5_nonneg (by omega : 0< n) hd]
  have hd2:(2:ℝ)≤ d:=by exact_mod_cast hd
  have hdlt:(d:ℝ)+ 1≤ n:=by exact_mod_cast hdn
  have ha:0< a:=by norm_num [a]
  have had:0< a*(d:ℝ):=mul_pos ha (by positivity)
  have ht0:a*(d:ℝ)-1≤ t:=by unfold t gapT a;linarith [eps5_pos (by omega : 0< n)]
  have hratio:(a*(d:ℝ)-1)/(a*(d:ℝ))≤ t/(1+ t):=by
    apply (div_le_div_iff₀ had (by linarith :0< 1+ t)).mpr
    nlinarith only [ht0]
  have hc:0≤((n-d-1:ℕ):ℝ):=by positivity
  have hm:=mul_le_mul_of_nonneg_left hratio hc
  have hcast:((n-d-1:ℕ):ℝ)=(n:ℝ)-(d:ℝ)-1:=by
    rw [Nat.cast_sub (by omega : 1≤ n-d),Nat.cast_sub (by omega : d≤ n),Nat.cast_one]
  have he:a*(d:ℝ)-1 + ((n-d-1:ℕ):ℝ)*((a*(d:ℝ)-1)/(a*(d:ℝ)))=
      ((n:ℝ)-(1-a)*(d:ℝ)-1)*((a*(d:ℝ)-1)/(a*(d:ℝ))):=by
    rw [hcast]
    field_simp
    ring
  have hratio_nonneg:0≤(a*(d:ℝ)-1)/(a*(d:ℝ)):=by
    apply div_nonneg _ had.le
    unfold a
    linarith
  have hbase:a*(n:ℝ)-1≤(n:ℝ)-(1-a)*(d:ℝ)-1:=by
    unfold a
    linarith
  have hml:=mul_le_mul_of_nonneg_right hbase hratio_nonneg
  change (a*(n:ℝ)-1)*((a*(d:ℝ)-1)/(a*(d:ℝ)))≤
      t+ 0+ 31/100+((n-d-1:ℕ):ℝ)*t/(1+ t)
  have hmm:((n-d-1:ℕ):ℝ)*((a*(d:ℝ)-1)/(a*(d:ℝ)))≤
    ((n-d-1:ℕ):ℝ)*t/(1+ t):=by simpa [mul_div_assoc] using hm
  calc
    _≤_:=hml
    _=a*(d:ℝ)-1 + ((n-d-1:ℕ):ℝ)*((a*(d:ℝ)-1)/(a*(d:ℝ))):=he.symm
    _≤ t+((n-d-1:ℕ):ℝ)*t/(1+ t):=add_le_add ht0 hmm
    _≤_:=by linarith

theorem q5_tail_term {n d:ℕ}(hn:128≤ n)(hd:2≤ d)(hdn:d< n):
    q5 n d≤ q5Const/(n:ℝ)*(1+ 100/(19*(d:ℝ))):=by
  let a:ℝ:=69/100
  let c:ℝ:=31/100
  have hn128:(128:ℝ)≤ n:=by exact_mod_cast hn
  have hd2:(2:ℝ)≤ d:=by exact_mod_cast hd
  have hnR:0<(n:ℝ):=by positivity
  have hdR:0<(d:ℝ):=by positivity
  have hA:0< a*(n:ℝ)-1:=by unfold a;linarith
  have hB:0< a*(d:ℝ)-1:=by unfold a;linarith
  have hhad:0< a*(d:ℝ):=by unfold a;positivity
  have hD:0< gapD n (31/100) (eps5 n) 0 d:=by linarith [D5_ge (by omega : 0< n) hd]
  have hq:q5 n d≤ c^2/((a*(n:ℝ)-1)*((a*(d:ℝ)-1)/(a*(d:ℝ)))):=by
    unfold q5 gapQ c
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hA (div_pos hB hhad)) (den5_lower hn hd hdn)
  have he:c^2/((a*(n:ℝ)-1)*((a*(d:ℝ)-1)/(a*(d:ℝ))))=
      c^2/(a*(n:ℝ)-1)*(1+ 1/(a*(d:ℝ)-1)):=by
    field_simp
    ring
  rw [he] at hq
  have hb: (19/100:ℝ)*(d:ℝ)≤ a*(d:ℝ)-1:=by unfold a;linarith
  have hr:1/(a*(d:ℝ)-1)≤ 100/(19*(d:ℝ)):=by
    apply (div_le_div_iff₀ hB (by positivity)).mpr
    have hh:=mul_le_mul_of_nonneg_left hb (by norm_num :0≤(100:ℝ))
    convert hh using 1; ring
  have h1:0≤ c^2/(a*(n:ℝ)-1):=by positivity
  have hq1:=mul_le_mul_of_nonneg_left (add_le_add_right hr (1:ℝ)) h1
  have hq2:c^2/(a*(n:ℝ)-1)≤ q5Const/(n:ℝ):=by
    have hp:0< a-1/128:=by norm_num [a]
    have hbase:(a-1/128)*(n:ℝ)≤ a*(n:ℝ)-1:=by nlinarith only [hn128]
    unfold q5Const c
    rw [div_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hp hnR) hbase
  have h3:0≤ 1+ 100/(19*(d:ℝ)):=by positivity
  have hm:=mul_le_mul_of_nonneg_right hq2 h3
  linarith only [hq,hq1,hm]

theorem q5_const_pos:0< q5Const:=by norm_num [q5Const]

theorem q5_large_bound {n d:ℕ}(hn:128≤ n)(hd:2≤ d)(hdn:d< n):
    q5 n d≤ 1/20:=by
  have h:=q5_tail_term hn hd hdn
  have hnR:(128:ℝ)≤ n:=by exact_mod_cast hn
  have hdR:(2:ℝ)≤ d:=by exact_mod_cast hd
  have h1:q5Const/(n:ℝ)≤ q5Const/128:=
    div_le_div_of_nonneg_left q5_const_pos.le (by norm_num) hnR
  have h2:100/(19*(d:ℝ))≤ 50/19:=by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith
  have hpos:0≤ 1+ 100/(19*(d:ℝ)):=by positivity
  have hm:=mul_le_mul h1 (add_le_add_right h2 (1:ℝ)) hpos (div_nonneg q5_const_pos.le (by norm_num))
  have hc:q5Const/128*(1+ 50/19)≤ 1/20:=by norm_num [q5Const]
  linarith only [h,hm,hc]

theorem q5_sum_bound {n:ℕ}(hn:128≤ n):
    ∑d∈Ico 2 n,q5 n d≤ q5Const*(1+(100/19:ℝ)*(1/16)):=
  by
    have ht:(∑d∈Ico 2 n,q5 n d)≤
        ∑d∈Ico 2 n,q5Const/(n:ℝ)*(1+ 100/(19*(d:ℝ))):=by
      apply sum_le_sum
      intro d hd
      exact q5_tail_term hn (mem_Ico.mp hd).1 (mem_Ico.mp hd).2
    have hnR:0<(n:ℝ):=by positivity
    have hsum:(∑d∈Ico 2 n,q5Const/(n:ℝ)*(1+ 100/(19*(d:ℝ)))) =
        q5Const/(n:ℝ)*(((n-2:ℕ):ℝ)+(100/19:ℝ)*∑d∈Ico 2 n,1/(d:ℝ)):=by
      rw [←mul_sum]
      congr 1
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,mul_one,mul_sum]
      congr 1
      apply sum_congr rfl
      intro d _
      ring
    rw [hsum] at ht
    have hH:=sum_nat_recip (by omega : 2≤ n)
    have hHratio:=harmonic_ratio_128 hn
    have hX:((n-2:ℕ):ℝ)≤ n:=by exact_mod_cast (Nat.sub_le n 2)
    have hB:( (n-2:ℕ):ℝ)+(100/19:ℝ)*∑d∈Ico 2 n,1/(d:ℝ) ≤
        (n:ℝ)+(100/19:ℝ)*harmonic n:=by nlinarith only [hH,hX]
    have hnon:0≤ q5Const/(n:ℝ):=div_nonneg q5_const_pos.le hnR.le
    have hh:=mul_le_mul_of_nonneg_left hB hnon
    have hE:q5Const/(n:ℝ)*((n:ℝ)+(100/19:ℝ)*harmonic n)=
        q5Const*(1+(100/19:ℝ)*(harmonic n/(n:ℝ))):=by field_simp
    rw [hE] at hh
    have hbound:=mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left hHratio (by norm_num :0≤(100/19:ℝ))) (1:ℝ)) q5_const_pos.le
    norm_num at hbound
    linarith only [ht,hh,hbound]

theorem center5_large {n:ℕ}(hn:128≤ n):
    0≤ eps5 n-31/100+ 0+∑d∈Ico 2 n,(eps5 n-q5 n d)/(1+ eps5 n-q5 n d):=by
  have hb:=center_total_bound (by omega : 2≤ n) (31/100) (eps5 n) 0 (1/20)
    (eps5_pos (by omega)).le (by norm_num)
    (fun d hd=>(q5_bounds (by omega) (mem_Ico.mp hd).1).1)
    (fun d hd=>q5_large_bound hn (mem_Ico.mp hd).1 (mem_Ico.mp hd).2)
  change (0:ℝ)-31/100+((n-1:ℕ):ℝ)*eps5 n/(1+ eps5 n)-
    (∑d∈Ico 2 n,q5 n d)/(1-1/20)≤
      eps5 n-31/100+ 0+∑d∈Ico 2 n,(eps5 n-q5 n d)/(1+ eps5 n-q5 n d) at hb
  have hN:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw [Nat.cast_sub (by omega : 1≤ n),Nat.cast_one]
  have he:((n-1:ℕ):ℝ)*eps5 n/(1+ eps5 n)=((n:ℝ)-1)*13/(20*(n:ℝ)+ 13):=by
    rw [hN];unfold eps5;field_simp
  rw [he] at hb
  have hfrac:((127:ℝ)*13/(20*128+ 13))≤((n:ℝ)-1)*13/(20*(n:ℝ)+ 13):=by
    have hnr:(128:ℝ)≤ n:=by exact_mod_cast hn
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    linarith
  have hs:=q5_sum_bound hn
  have hh:(∑d∈Ico 2 n,q5 n d)/(1-1/20)≤
      (q5Const*(1+(100/19:ℝ)*(1/16)))/(1-1/20):=
    div_le_div_of_nonneg_right hs (by norm_num)
  norm_num [q5Const] at hh hfrac hb ⊢
  linarith

#print axioms center5_large
end
end Pancake
