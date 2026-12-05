module
public import NormingBase

@[expose] public section
noncomputable section
namespace ErdosDiscreteNorm
open Finset
open scoped BigOperators

theorem scale_add (r s j : ℕ) : scale r (s+j) = scale r s * 2^j := by
  unfold scale
  rw [pow_add,Nat.mul_assoc]

theorem band_frequency_bounds {D r s a b : ℕ}
    (hs : s < bandCount D r) (ha : a < scale r s) (hb : b < scale r s) :
    0 < offset (scale r s) a b ∧ offset (scale r s) a b < D ∧
      0 < D-offset (scale r s) a b ∧ D+offset (scale r s) a b ≤ 2*D := by
  obtain ⟨h1,h2⟩ := offset_bounds ha hb
  have h3 := bandCount_before hs
  omega

theorem weightedSum_one (D r : ℕ) :
    weightedSum D r (fun _ => 1) = (bandCount D r:ℂ) := by
  unfold weightedSum
  simp only [mul_one]
  have hscale : ∀ L : ℕ, 0<L →
      (∑ _a ∈ Finset.range L, ∑ _b ∈ Finset.range L, termWeight L) = (1:ℂ) := by
    intro L hL
    have hLc : (L:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,termWeight]
    field_simp [hLc]
  calc
    _ = ∑ _s ∈ Finset.range (bandCount D r), (1:ℂ) := by
      apply Finset.sum_congr rfl
      intro s _hs
      exact hscale _ (scale_pos _ _)
    _ = _ := by simp [nsmul_eq_mul]

theorem weightedSum_add (D r : ℕ) (f h : ℕ → ℂ) :
    weightedSum D r (fun j => f j + h j) = weightedSum D r f + weightedSum D r h := by
  simp only [weightedSum,mul_add,Finset.sum_add_distrib]

theorem weightedSum_sub (D r : ℕ) (f h : ℕ → ℂ) :
    weightedSum D r (fun j => f j - h j) = weightedSum D r f - weightedSum D r h := by
  simp only [weightedSum,mul_sub,Finset.sum_sub_distrib]

theorem weightedSum_mul (D r : ℕ) (c : ℂ) (f : ℕ → ℂ) :
    weightedSum D r (fun j => c * f j) = c * weightedSum D r f := by
  unfold weightedSum
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _hs
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro b _hb
  ring

/-- Sum of reciprocal dyadic scales, with an exact telescoping identity. -/
theorem sum_inv_scale_eq (r J : ℕ) :
    (∑ s ∈ Finset.range J, (1:ℝ)/(scale r s:ℝ)) =
      2/((r+1:ℕ):ℝ)-2/(scale r J:ℝ) := by
  induction J with
  | zero =>
    simp [scale_start]
  | succ J ih =>
    rw [Finset.sum_range_succ,ih,scale_succ]
    push_cast
    have hL : (scale r J:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (scale_pos r J))
    have hr : ((r+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp [hL,hr]; ring

theorem sum_inv_scale_le (r J : ℕ) :
    (∑ s ∈ Finset.range J, (1:ℝ)/(scale r s:ℝ)) ≤ 2/((r+1:ℕ):ℝ) := by
  rw [sum_inv_scale_eq]
  exact sub_le_self _ (by positivity)

theorem sum_inv_two_pow_le (J : ℕ) :
    (∑ s ∈ Finset.range J, ((2:ℝ)^s)⁻¹) ≤ 2 := by
  have h := sum_inv_scale_le 0 J
  simpa [scale,one_div] using h

theorem sum_scales_le (r J : ℕ) :
    (∑ s ∈ Finset.range J, (scale r s:ℝ)) ≤ (scale r J:ℝ) := by
  induction J with
  | zero => positivity
  | succ J ih =>
    rw [Finset.sum_range_succ,scale_succ]
    push_cast
    linarith

/-- Uniform sum of the two geometric packet bounds. It uses δ=|sin(t/2)|,
so no reduction of t to a principal period is needed. -/
theorem dyadic_two_bounds_sum (r J : ℕ) (δ : ℝ) (hδ : 0≤δ)
    (f : ℕ → ℝ)
    (hsmall : ∀ s, f s ≤ 4*(scale r s:ℝ)*δ)
    (hlarge : ∀ s, 0<δ → f s ≤ (((scale r s:ℝ)*δ)^2)⁻¹) :
    (∑ s ∈ Finset.range J, f s) ≤ 10 := by
  by_cases hz : δ=0
  · calc
      _ ≤ ∑ _s ∈ Finset.range J, (0:ℝ) := by
        apply Finset.sum_le_sum
        intro s _hs
        simpa [hz] using hsmall s
      _ = 0 := by simp
      _ ≤ 10 := by norm_num
  have hδp : 0<δ := lt_of_le_of_ne hδ (Ne.symm hz)
  have hex : ∃ k : ℕ, (1:ℝ) < (scale r k:ℝ)*δ := by
    obtain ⟨k,hk⟩ := exists_nat_gt ((1:ℝ)/δ)
    have hpow : k ≤ scale r k := by
      have hp : k ≤ 2^k := (Nat.lt_two_pow_self (n := k)).le
      exact hp.trans (by
        unfold scale
        simp [show 1≤r+1 by omega])
    have hh : (k:ℝ) ≤ (scale r k:ℝ) := by exact_mod_cast hpow
    refine ⟨k,?_⟩
    exact (div_lt_iff₀ hδp).1 hk |>.trans_le (mul_le_mul_of_nonneg_right hh hδ)
  let K := min J (Nat.find hex)
  have hKJ : K≤J := min_le_left _ _
  have hKfind : K≤Nat.find hex := min_le_right _ _
  have hsmallK : ∀ s<K, (scale r s:ℝ)*δ≤1 := by
    intro s hs
    exact le_of_not_gt (Nat.find_min hex (hs.trans_le hKfind))
  have hsumsmall : (∑ s ∈ Finset.range K, f s) ≤ 8 := by
    by_cases hk0 : K=0
    · simp [hk0]
    let k := K-1
    have hk : K=k+1 := by omega
    have hlast : (scale r k:ℝ)*δ≤1 := hsmallK k (by omega)
    calc
      _ ≤ ∑ s ∈ Finset.range K, (4*δ)*(scale r s:ℝ) := by
        apply Finset.sum_le_sum
        intro s _hs
        calc f s ≤ 4*(scale r s:ℝ)*δ := hsmall s
             _ = (4*δ)*(scale r s:ℝ) := by ring
      _ = (4*δ)*(∑ s ∈ Finset.range K, (scale r s:ℝ)) :=
        (Finset.mul_sum ..).symm
      _ ≤ (4*δ)*(scale r K:ℝ) :=
        mul_le_mul_of_nonneg_left (sum_scales_le r K) (by positivity)
      _ = 8*((scale r k:ℝ)*δ) := by
        rw [hk,scale_succ]
        push_cast
        ring
      _ ≤ 8 := by linarith
  have hsumlarge : (∑ s ∈ Finset.range (J-K), f (K+s)) ≤ 2 := by
    by_cases hK_eq : J=K
    · simp [hK_eq]
    have hKlt : K<J := lt_of_le_of_ne hKJ (Ne.symm hK_eq)
    have hKis : K=Nat.find hex := by
      unfold K
      by_cases h : J≤Nat.find hex
      · have hkEq : K=J := min_eq_left h
        omega
      · exact min_eq_right (by omega)
    have hcross : (1:ℝ)<(scale r K:ℝ)*δ := by
      rw [hKis]
      exact Nat.find_spec hex
    calc
      _ ≤ ∑ s ∈ Finset.range (J-K), ((2:ℝ)^s)⁻¹ := by
        apply Finset.sum_le_sum
        intro s _hs
        have hp : (0:ℝ)<(2:ℝ)^s := by positivity
        have hp1 : (1:ℝ)≤(2:ℝ)^s := one_le_pow₀ (by norm_num)
        have hbase : (2:ℝ)^s≤(scale r (K+s):ℝ)*δ := by
          rw [scale_add]
          push_cast
          have h := mul_le_mul_of_nonneg_right hcross.le hp.le
          calc
            (2:ℝ)^s = 1*(2:ℝ)^s := (one_mul _).symm
            _ ≤ ((scale r K:ℝ)*δ)*(2:ℝ)^s := h
            _ = (scale r K:ℝ)*(2:ℝ)^s*δ := by ring
        have hbase1 : (1:ℝ)≤(scale r (K+s):ℝ)*δ := hp1.trans hbase
        have hsquare : (2:ℝ)^s≤((scale r (K+s):ℝ)*δ)^2 := by
          have h := mul_le_mul_of_nonneg_right hbase1
            (show 0≤(scale r (K+s):ℝ)*δ by positivity)
          rw [one_mul,← pow_two] at h
          exact hbase.trans h
        exact (hlarge _ hδp).trans ((inv_le_inv₀ (by positivity) hp).2 hsquare)
      _ ≤ 2 := sum_inv_two_pow_le _
  have hsum : (∑ s ∈ Finset.range J, f s) =
      (∑ s ∈ Finset.range K, f s)+(∑ s ∈ Finset.range (J-K), f (K+s)) := by
    calc
      (∑ s ∈ Finset.range J, f s) =
          ∑ s ∈ Finset.range (K+(J-K)), f s := by rw [Nat.add_sub_of_le hKJ]
      _ = _ := by simp [Finset.sum_range_add,Nat.add_comm]
  rw [hsum]
  linarith

/-- Number of dyadic bands controls the true logarithmic ratio. -/
theorem logarithm_le_bandCount (D r : ℕ) :
    1+Real.log (1+(D:ℝ)/((r+1:ℕ):ℝ)) ≤
      1+Real.log 4+(bandCount D r:ℝ)*Real.log 2 := by
  have hr : (0:ℝ)<((r+1:ℕ):ℝ) := by positivity
  have hstop : (D:ℝ)≤3*((r+1:ℕ):ℝ)*(2:ℝ)^(bandCount D r) := by
    exact_mod_cast (show D≤3*(r+1)*2^(bandCount D r) by
      have h:=bandCount_stop D r
      simpa [scale,Nat.mul_assoc] using h)
  have hdiv : (D:ℝ)/((r+1:ℕ):ℝ)≤3*(2:ℝ)^(bandCount D r) := by
    apply (div_le_iff₀ hr).2
    calc
      (D:ℝ) ≤ 3*((r+1:ℕ):ℝ)*(2:ℝ)^(bandCount D r) := hstop
      _ = _ := by ring
  have hp : (1:ℝ)≤(2:ℝ)^(bandCount D r) := one_le_pow₀ (by norm_num)
  have harg : 1+(D:ℝ)/((r+1:ℕ):ℝ)≤4*(2:ℝ)^(bandCount D r) := by linarith
  have hp0 : (0:ℝ)<1+(D:ℝ)/((r+1:ℕ):ℝ) := by positivity
  have hh := Real.log_le_log hp0 harg
  rw [Real.log_mul (by norm_num : (4:ℝ)≠0) (by positivity),
    Real.log_pow] at hh
  linarith

theorem log_bound_of_bandCount {D r : ℕ} {K : ℝ}
    (hK : 1≤K) (hJ : (bandCount D r:ℝ)≤52*K) :
    1+Real.log (1+(D:ℝ)/((r+1:ℕ):ℝ)) ≤ 100*K := by
  have hlog2 : Real.log 2≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  have hlog4 : Real.log 4≤3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    norm_num at h
    exact h
  have hmul : (bandCount D r:ℝ)*Real.log 2≤(bandCount D r:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hlog2 (show (0:ℝ)≤(bandCount D r:ℝ) by positivity)
  have hh := logarithm_le_bandCount D r
  linarith

end ErdosDiscreteNorm
