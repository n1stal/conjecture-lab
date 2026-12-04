module
public import NLFTStripInverse
public import NLFTListGeometry

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

lemma strip_block_congr (s:Mode)(F G:ℤ→ℂ)(lo:ℤ)(n:ℕ)
    (h:∀ k:ℤ,lo≤k→k<lo+(n:ℤ)→F k=G k):block s F lo n=block s G lo n := by
  unfold block intervalList
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi':i<n:=List.mem_range.mp hi
  rw [h (lo+(i:ℤ)) (by omega) (by omega)]

lemma strip_admissible_zero (s:Mode):Admissible s 0 := by cases s <;> simp [Admissible]

/-- Finite inverse scattering via actual normalized transfers.  In
compact mode no intermediate outer condition is assumed or needed; in
split mode its true anti-analytic reciprocal is preserved at each step. -/
theorem finite_layer_strip_block (s:Mode)(p:LoopPair)(N:ℕ)(h:StripBand N p)
    (hd:pairDet s p=1)(hp:StripPositive p)(hInv:s=.split→StripAntiInverse p):
    ∃ F:ℤ→ℂ,(∀k,Admissible s (F k)) ∧
      (∀k,(k<0∨(N:ℤ)<k)→F k=0) ∧ block s F 0 (N+1)=p := by
  induction N generalizing p with
  | zero=>
    let f:=stripAmplitude p 0
    let F:ℤ→ℂ:=fun k=>if k=0 then f else 0
    have hf:Admissible s f:=strip_admissible s p 0 h hd (strip_const_ne p hp) hInv
    refine ⟨F,?_,?_,?_⟩
    · intro k
      by_cases hk:k=0
      · simpa [F,hk] using hf
      · simpa [F,hk] using strip_admissible_zero s
    · intro k hk
      have hn:k≠0:=by omega
      simp [F,hn]
    · rw [block_succ,block_zero,one_pairMul]
      have hbase:=strip_base s p h hd hp hf
      simpa [F,f] using hbase.symm
  | succ N ih=>
    let f:=stripAmplitude p (N+1)
    let q:=stripPair s p (N+1)
    have h0:=strip_const_ne p hp
    have hf:Admissible s f:=strip_admissible s p (N+1) h hd h0 hInv
    have hq:StripBand N q:=strip_band_step s p N h hd h0
    have hqd:pairDet s q=1:=strip_det s p (N+1) hd hf
    have hqp:StripPositive q:=strip_positive s p (N+1) hp hf
    have hqInv:s=.split→StripAntiInverse q := by
      intro he
      subst s
      exact strip_split_inverse p (N+1) h hd h0 (hInv rfl)
    obtain ⟨G,hGa,hGs,hG⟩:=ih q hq hqd hqp hqInv
    let F:ℤ→ℂ:=fun k=>if k=(N:ℤ)+1 then f else G k
    refine ⟨F,?_,?_,?_⟩
    · intro k
      by_cases hk:k=(N:ℤ)+1
      · simpa [F,hk] using hf
      · simpa [F,hk] using hGa k
    · intro k hk
      have hn:k≠(N:ℤ)+1:=by omega
      have hGout:k<0∨(N:ℤ)<k:=by omega
      simp [F,hn,hGs k hGout]
    · have he:block s F 0 (N+1)=block s G 0 (N+1) := by
        apply strip_block_congr
        intro k _ hk
        have hn:k≠(N:ℤ)+1:=by omega
        simp [F,hn]
      change block s F 0 (N+1+1)=p
      rw [block_succ,he,hG]
      simp only [zero_add]
      have htop:F ((N+1:ℕ):ℤ)=f := by simp [F]
      rw [htop]
      exact strip_reconstruct s p (N+1) hf

/-- The same inverse in strictly increasing native list form, so all
existing physical list estimates apply literally. -/
theorem finite_layer_strip (s:Mode)(p:LoopPair)(N:ℕ)(h:StripBand N p)
    (hd:pairDet s p=1)(hp:StripPositive p)(hInv:s=.split→StripAntiInverse p):
    ∃ L:List (ℤ × ℂ),OrderedL L ∧
      (∀ x∈L,0≤x.1 ∧ x.1≤(N:ℤ) ∧ Admissible s x.2) ∧ finiteProduct s L=p := by
  obtain ⟨F,hFa,hFs,hEq⟩:=finite_layer_strip_block s p N h hd hp hInv
  refine ⟨intervalList F 0 (N+1),ordered_interval _ _ _,?_,hEq⟩
  intro x hx
  have hh:=mem_interval F 0 (N+1) x hx
  refine ⟨hh.1,by omega,?_⟩
  rw [hh.2.2]
  exact hFa _

/-- Each compact physical factor is at least the common normalizer:
the other factors are all in (0,1]. -/
lemma strip_compact_factor_ge_product (F:ℤ→ℂ)(lo:ℤ)(n i:ℕ)(hi:i<n):
    normalizerProduct .compact F lo n≤normalizer .compact (F (lo+(i:ℤ))) := by
  induction n generalizing i with
  | zero=>omega
  | succ n ih=>
    rw [normalizerProduct_succ]
    by_cases he:i=n
    · subst i
      exact (mul_le_mul_of_nonneg_right (normalizerProduct_compact_le_one F lo n)
        (normalizer_pos _ _ (admissible_compact _)).le).trans_eq (one_mul _)
    · have hn:i<n:=by omega
      have h₀:0≤normalizerProduct .compact F lo n:=
        (normalizerProduct_pos .compact F lo n (fun _=>admissible_compact _)).le
      exact ((mul_le_mul_of_nonneg_left (normalizer_compact_le_one _) h₀).trans_eq (mul_one _)).trans
        (ih i hn)

lemma strip_split_product_ge_one (F:ℤ→ℂ)(lo:ℤ)(n:ℕ)(h:∀k,Admissible .split (F k)):
    1≤normalizerProduct .split F lo n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [normalizerProduct_succ]
    have h₁:=normalizer_split_ge_one (F (lo+(n:ℤ))) (h (lo+(n:ℤ)))
    exact (show (1:ℝ)≤1*1 by norm_num).trans
      (mul_le_mul ih h₁ (by norm_num) (le_trans (by norm_num) ih))

/-- Each split factor is at most the common normalizer, since the
other factors all exceed or equal one. -/
lemma strip_split_factor_le_product (F:ℤ→ℂ)(lo:ℤ)(n i:ℕ)(hi:i<n)
    (h:∀k,Admissible .split (F k)):
    normalizer .split (F (lo+(i:ℤ)))≤normalizerProduct .split F lo n := by
  induction n generalizing i with
  | zero=>omega
  | succ n ih=>
    rw [normalizerProduct_succ]
    by_cases he:i=n
    · subst i
      have hh:=mul_le_mul_of_nonneg_right (strip_split_product_ge_one F lo n h)
        (normalizer_pos .split (F (lo+(n:ℤ))) (h (lo+(n:ℤ)))).le
      rw [one_mul] at hh
      exact hh
    · have hn:i<n:=by omega
      have hge:1≤normalizer .split (F (lo+(n:ℤ))):=normalizer_split_ge_one _ (h _)
      have hp:0≤normalizerProduct .split F lo n:=(normalizerProduct_pos .split F lo n h).le
      have hmul:=mul_le_mul_of_nonneg_left hge hp
      rw [mul_one] at hmul
      exact (ih i hn).trans hmul

/-- A common constant term near one controls every actual stripped
amplitude, with exact squared inequalities in both physical modes. -/
theorem strip_compact_cap_from_normalizer (F:ℤ→ℂ)(lo:ℤ)(n i:ℕ)(hi:i<n):
    (normalizerProduct .compact F lo n)^2*(1+‖F (lo+(i:ℤ))‖^2)≤1 := by
  let c:=F (lo+(i:ℤ))
  have h:=strip_compact_factor_ge_product F lo n i hi
  have hp:0≤normalizerProduct .compact F lo n:=
    (normalizerProduct_pos .compact F lo n (fun _=>admissible_compact _)).le
  have hs:normalizer .compact c^2*(1+‖c‖^2)=1:=by
    have hh:=normalizer_sq .compact c (admissible_compact c)
    simp only [signR_compact,neg_mul,one_mul,sub_neg_eq_add] at hh
    exact hh
  have hm:normalizerProduct .compact F lo n^2≤normalizer .compact c^2:=pow_le_pow_left₀ hp h _
  calc
    _ ≤ normalizer .compact c^2*(1+‖c‖^2):=mul_le_mul_of_nonneg_right hm (by positivity)
    _ = 1:=hs

theorem strip_split_cap_from_normalizer (F:ℤ→ℂ)(lo:ℤ)(n i:ℕ)(hi:i<n)
    (h:∀k,Admissible .split (F k)):
    1≤(normalizerProduct .split F lo n)^2*(1-‖F (lo+(i:ℤ))‖^2) := by
  let c:=F (lo+(i:ℤ))
  have hl:=strip_split_factor_le_product F lo n i hi h
  have ha:=(admissible_split_iff (F (lo+(i:ℤ)))).mp (h (lo+(i:ℤ)))
  have hpos:0≤1-‖c‖^2:=by nlinarith [norm_nonneg c,ha]
  have hs:normalizer .split c^2*(1-‖c‖^2)=1:=by
    have hh:=normalizer_sq .split c (h (lo+(i:ℤ)))
    simpa only [signR_split,one_mul] using hh
  have hm:normalizer .split c^2≤normalizerProduct .split F lo n^2:=
    pow_le_pow_left₀ (normalizer_pos _ _ (h (lo+(i:ℤ)))).le hl _
  calc
    1 = normalizer .split c^2*(1-‖c‖^2):=hs.symm
    _ ≤ _:=mul_le_mul_of_nonneg_right hm hpos

#print axioms finite_layer_strip_block
#print axioms finite_layer_strip
#print axioms strip_compact_cap_from_normalizer
#print axioms strip_split_cap_from_normalizer
end BaxterNLFT
end
