module

public import PairM6Scalar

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
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

theorem harmonic96_sharp : harmonic 96≤ 21/4:=by
  have h:(∑i∈range 96,(1:ℚ)/(i+ 1:ℚ))≤ 21/4:=by
    decide +kernel
  rw [harmonic_range]
  have hR : ((∑ i∈range 96,(1:ℚ)/(i+1:ℚ)):ℝ)≤((21/4:ℚ):ℝ):=by exact_mod_cast h
  push_cast at hR
  exact hR

theorem harmonic_ratio_96_sharp {n:ℕ}(hn:96≤ n):
    harmonic n/(n:ℝ)≤ 7/128:=by
  have h:=harmonic_ratio_mono (by omega : 0< 96) hn
  have hh:=div_le_div_of_nonneg_right harmonic96_sharp (by norm_num :0≤(96:ℝ))
  norm_num at h hh ⊢
  linarith

theorem D6_large_other96 {n d:ℕ}(hn:96≤ n)(hd:3≤ d)(hdn:d< n):
    (43/64:ℝ)*(n:ℝ)*(((d:ℝ)-2)/((d:ℝ)+ 1))≤ D6 n (eps6 n) d:=by
  let p:ℝ:=((d:ℝ)-2)/((d:ℝ)+ 1)
  have h:=D6_other_raw (by omega) hd hdn
  have hnR:0<(n:ℝ):=by positivity
  have hp:1/4≤ p:=by
    unfold p
    have hdR:(3:ℝ)≤ d:=by exact_mod_cast hd
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hh: harmonic n≤(7/128:ℝ)*(n:ℝ):=(div_le_iff₀ hnR).mp (harmonic_ratio_96_sharp hn)
  have hmul:=mul_le_mul_of_nonneg_left hp (show 0≤(n:ℝ) by positivity)
  change (n:ℝ)*p-(3/2:ℝ)*harmonic n≤_ at h
  change (43/64:ℝ)*(n:ℝ)*p≤_
  nlinarith only [h,hh,hmul]

theorem q6_large_other96 {n d:ℕ}(hn:96≤ n)(hd:3≤ d)(hdn:d< n):
    0< D6 n (eps6 n) d ∧ q6n n d≤(16/43:ℝ)/(n:ℝ)*(1+ 3/((d:ℝ)-2)):=by
  let p:ℝ:=((d:ℝ)-2)/((d:ℝ)+ 1)
  have hD:=D6_large_other96 hn hd hdn
  have hp:0< p:=by
    unfold p
    apply div_pos
    · have hdR:(3:ℝ)≤ d:=by exact_mod_cast hd
      linarith
    · positivity
  have hnR:0<(n:ℝ):=by positivity
  have hpos:0<(43/64:ℝ)*(n:ℝ)*p:=by positivity
  refine ⟨lt_of_lt_of_le hpos hD,?_⟩
  have h:=div_le_div_of_nonneg_left (by norm_num :0≤(1/4:ℝ)) hpos hD
  have he:(1/4:ℝ)/((43/64:ℝ)*(n:ℝ)*p)=
      (16/43:ℝ)/(n:ℝ)*(1+ 3/((d:ℝ)-2)):=by
    unfold p
    have hdR:(3:ℝ)≤ d:=by exact_mod_cast hd
    have h2:(d:ℝ)-2≠0:=by linarith
    field_simp
    ring
  rw [he] at h
  exact h

theorem q6_large_two96 {n:ℕ}(hn:96≤ n):
    0< D6 n (eps6 n) 2 ∧ q6n n 2≤ 2/((n-3:ℕ):ℝ):=by
  have hD:=D6_two (by omega :3≤ n)
  have hn3:0<((n-3:ℕ):ℝ):=by exact_mod_cast (show 0<n-3 by omega)
  have hpos:0<((n-3:ℕ):ℝ)/8:=by positivity
  refine ⟨lt_of_lt_of_le hpos hD,?_⟩
  have h:=div_le_div_of_nonneg_left (by norm_num :0≤(1/4:ℝ)) hpos hD
  have he:(1/4:ℝ)/(((n-3:ℕ):ℝ)/8)=2/((n-3:ℕ):ℝ):=by
    field_simp
    norm_num
  rw [he] at h
  exact h

theorem q6_large_bounds96 {n d:ℕ}(hn:96≤ n)(hd:2≤ d)(hdn:d< n):
    0< D6 n (eps6 n) d ∧ 0≤ q6n n d ∧ q6n n d≤ 1/40:=by
  by_cases h:d=2
  · subst d
    obtain ⟨hD,hq⟩:=q6_large_two96 hn
    have h2:2/((n-3:ℕ):ℝ)≤ 1/40:=by
      have hp: (93:ℝ)≤((n-3:ℕ):ℝ):=by exact_mod_cast (show 93≤ n-3 by omega)
      apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
      linarith
    exact ⟨hD,by unfold q6n q6;exact div_nonneg (by norm_num) hD.le,hq.trans h2⟩
  · have hd3:3≤ d:=by omega
    obtain ⟨hD,hq⟩:=q6_large_other96 hn hd3 hdn
    have hnR:(96:ℝ)≤ n:=by exact_mod_cast hn
    have hdR:(3:ℝ)≤ d:=by exact_mod_cast hd3
    have h1:(16/43:ℝ)/(n:ℝ)≤(16/43:ℝ)/96:=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
    have h2:3/((d:ℝ)-2)≤ 3:=by
      apply (div_le_iff₀ (by linarith :0<(d:ℝ)-2)).mpr
      linarith
    have hdR2:0<(d:ℝ)-2:=by linarith
    have hnon:0≤1+3/((d:ℝ)-2):=by positivity
    have hm:=mul_le_mul h1 (add_le_add_right h2 (1:ℝ)) hnon (by norm_num)
    have hnum:(16/43:ℝ)/96*(1+ 3)≤ 1/40:=by norm_num
    exact ⟨hD,by unfold q6n q6;exact div_nonneg (by norm_num) hD.le,hq.trans (hm.trans hnum)⟩

theorem q6_sum_bound96 {n:ℕ}(hn:96≤ n):
    ∑d∈Ico 2 n,q6n n d≤ 2/93+(16/43:ℝ)*(1+ 21/128):=by
  rw [sum_two_split n (by omega)]
  have h1:q6n n 2≤ 2/93:=by
    have h:2/((n-3:ℕ):ℝ)≤ 2/93:=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by exact_mod_cast (show 93≤ n-3 by omega))
    exact (q6_large_two96 hn).2.trans h
  have hs:(∑d∈Ico 3 n,q6n n d)≤
      ∑d∈Ico 3 n,(16/43:ℝ)/(n:ℝ)*(1+ 3/((d:ℝ)-2)):=by
    apply sum_le_sum
    intro d hd
    exact (q6_large_other96 hn (mem_Ico.mp hd).1 (mem_Ico.mp hd).2).2
  have he:(∑d∈Ico 3 n,(16/43:ℝ)/(n:ℝ)*(1+ 3/((d:ℝ)-2)))=
      (16/43:ℝ)/(n:ℝ)*(((n-3:ℕ):ℝ)+ 3*harmonic (n-3)):=by
    rw [←mul_sum]
    congr 1
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,mul_one]
    congr 1
    rw [harmonic_range,mul_sum,Finset.sum_Ico_eq_sum_range]
    apply sum_congr rfl
    intro i _
    push_cast
    ring_nf
  rw [he] at hs
  have hcount:((n-3:ℕ):ℝ)≤ n:=by exact_mod_cast Nat.sub_le n 3
  have hH:=harmonic_mono (show n-3≤ n by omega)
  have hratio:=harmonic_ratio_96_sharp hn
  have hsum:((n-3:ℕ):ℝ)+ 3*harmonic (n-3)≤(n:ℝ)+ 3*harmonic n:=by linarith
  have hm:=mul_le_mul_of_nonneg_left hsum (show 0≤(16/43:ℝ)/(n:ℝ) by positivity)
  have heq:(16/43:ℝ)/(n:ℝ)*((n:ℝ)+ 3*harmonic n)=(16/43:ℝ)*(1+ 3*(harmonic n/(n:ℝ))):=by
    field_simp
  rw [heq] at hm
  have h2:(16/43:ℝ)*(1+ 3*(harmonic n/(n:ℝ)))≤(16/43:ℝ)*(1+ 21/128):=by linarith
  linarith

theorem center6_large96 {n:ℕ}(hn:96≤ n):
    0≤ eps6 n-1/2+∑d∈Ico 2 n,(eps6 n-q6n n d)/(1+ eps6 n-q6n n d):=by
  have hs:(∑d∈Ico 2 n,(eps6 n/(1+ eps6 n)-q6n n d/(1-1/40)))≤
    ∑d∈Ico 2 n,(eps6 n-q6n n d)/(1+ eps6 n-q6n n d):=by
    apply sum_le_sum
    intro d hd
    have h:=q6_large_bounds96 hn (mem_Ico.mp hd).1 (mem_Ico.mp hd).2
    exact center_term_bound _ _ _ (eps6_pos (by omega)).le h.2.1 h.2.2 (by norm_num)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,←sum_div] at hs
  have he:eps6 n/(1+ eps6 n)=1/((n:ℝ)+ 1):=by unfold eps6;field_simp
  rw [he] at hs
  have hN:((n-2:ℕ):ℝ)=(n:ℝ)-2:=by rw [Nat.cast_sub (by omega :2≤ n),Nat.cast_ofNat]
  rw [hN] at hs
  have hpos:0<(n:ℝ):=by positivity
  have hfrac:(95/97:ℝ)≤((n:ℝ)-1)/((n:ℝ)+ 1):=by
    have hnR:(96:ℝ)≤ n:=by exact_mod_cast hn
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    linarith
  have hsmall:1/((n:ℝ)+ 1)≤ eps6 n:=by
    unfold eps6
    exact div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
  have heq:((n:ℝ)-2)*(1/((n:ℝ)+ 1))+ 1/((n:ℝ)+ 1)=((n:ℝ)-1)/((n:ℝ)+ 1):=by ring
  have hh:(∑d∈Ico 2 n,q6n n d)/(1-1/40)≤(2/93+(16/43:ℝ)*(1+ 21/128))/(1-1/40):=
    div_le_div_of_nonneg_right (q6_sum_bound96 hn) (by norm_num)
  have hs' : ((n:ℝ)-2)*(1/((n:ℝ)+1)) ≤
      (∑d∈Ico 2 n,(eps6 n-q6n n d)/(1+eps6 n-q6n n d))+
      (∑d∈Ico 2 n,q6n n d)/(1-1/40):=by linarith only [hs]
  have hsum:=add_le_add hs' hsmall
  rw [heq] at hsum
  norm_num at hh hsum hfrac ⊢
  linarith only [hsum,hh,hfrac]

#print axioms center6_large96
end
end Pancake
