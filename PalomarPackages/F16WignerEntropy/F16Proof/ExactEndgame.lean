module
public import F16Proof.ScalarBounds
@[expose] public section
namespace F16
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- The averaged Fourier master inequality needs only these derived real
numbers. This is an internal arithmetic lemma, not a physical endpoint. -/
theorem impossible_shannon_many
    (M η tv k g bad : ℝ)
    (hM : 4 ≤ M) (hη : η < 121/37800)
    (htv : tv < 129/1000) (hk : k < 251/250)
    (hbad0 : 0 ≤ bad)
    (hbad : bad*(1-k/(121/100)) ≤ tv)
    (hg : g^2 ≤ ((121/100)^2+(121/100)/M)/2)
    (hmaster : (1-g)/2*(1-bad) ≤ 2*η) : False := by
  have hM0 : 0 < M := by linarith
  have hinv : (121/100:ℝ)/M ≤ (121/100)/4 := by
    apply (div_le_iff₀ hM0).mpr
    linarith
  have hg' : g < 47/50 := by
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ g+47/50 by linarith)
    nlinarith
  have hb' : bad < 379/500 := by
    by_contra! h
    have hd : 0 ≤ (1-(251/250)/(121/100):ℝ) := by norm_num
    have h1 := mul_le_mul_of_nonneg_left
      (show (1-(251/250)/(121/100):ℝ)≤1-k/(121/100) by linarith) hbad0
    have h2 := mul_le_mul_of_nonneg_right h hd
    linarith
  have hprod1 := mul_le_mul_of_nonneg_right
    (show 3/100≤(1-g)/2 by linarith) (show 0≤1-bad by linarith)
  have hprod2 := mul_le_mul_of_nonneg_left
    (show 121/500≤1-bad by linarith) (by norm_num : (0:ℝ)≤3/100)
  linarith

theorem impossible_renyi_all
    (M η tv k g bad : ℝ)
    (hM : 2 ≤ M) (hη : η ≤ 1/600)
    (htv : tv < 9/100) (hk : k < 501/500)
    (hbad0 : 0 ≤ bad)
    (hbad : bad*(1-k/(23/20)) ≤ tv)
    (hg : g^2 ≤ ((23/20)^2+(23/20)/M)/2)
    (hmaster : (1-g)/2*(1-bad) ≤ 2*η) : False := by
  have hM0 : 0 < M := by linarith
  have hinv : (23/20:ℝ)/M ≤ (23/20)/2 := by
    apply (div_le_iff₀ hM0).mpr
    linarith
  have hg' : g < 39/40 := by
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ g+39/40 by linarith)
    nlinarith
  have hb' : bad < 7/10 := by
    by_contra! h
    have hd : 0 ≤ (1-(501/500)/(23/20):ℝ) := by norm_num
    have h1 := mul_le_mul_of_nonneg_left
      (show (1-(501/500)/(23/20):ℝ)≤1-k/(23/20) by linarith) hbad0
    have h2 := mul_le_mul_of_nonneg_right h hd
    linarith
  have hprod1 := mul_le_mul_of_nonneg_right
    (show 1/80≤(1-g)/2 by linarith) (show 0≤1-bad by linarith)
  have hprod2 := mul_le_mul_of_nonneg_left
    (show 3/10≤1-bad by linarith) (by norm_num : (0:ℝ)≤1/80)
  linarith

theorem impossible_shannon_one (c d : ℝ)
    (hc : 0 < c) (hd : 0 ≤ d) (hu : d < (27/40)*c^2)
    (hl : (12/25)*c^4 ≤ d^2) : False := by
  have hpos : 0 < (27/40)*c^2 := by positivity
  have hh := mul_pos (sub_pos.mpr hu) (show 0 < (27/40)*c^2+d by positivity)
  have hgap := mul_pos
    (by norm_num : (0:ℝ)<12/25-(27/40)^2) (show 0<c^4 by positivity)
  nlinarith

theorem normalized_error_bound (a eps eta : ℝ)
    (ha : 1-eps ≤ a) (he0 : 0 ≤ eps) (he1 : eps < 1)
    (heta : 0 ≤ eta)
    (h : (a-1)^2+a*eta ≤ eps^2) :
    eta ≤ eps^2/(1-eps) := by
  apply (le_div_iff₀ (by linarith : 0<1-eps)).mpr
  have hle:=mul_le_mul_of_nonneg_right ha heta
  nlinarith [sq_nonneg (a-1)]

theorem shannon_metrics
    (Δ eps eta t z d tv k : ℝ)
    (hΔ : 0 ≤ Δ) (hΔmax : Δ ≤ 1/960)
    (he0 : 0 ≤ eps) (he : eps ≤ Real.sqrt ((8/3)*Δ)+Real.sqrt 2*Δ)
    (hη0 : 0 ≤ eta) (hη : eta ≤ eps^2/(1-eps))
    (ht : 1-Δ ≤ t) (ht0 : 0<t)
    (hz0 : 0≤z) (hzl : -(32/3)*Δ≤z-1) (hzu : z-1≤(8/3)*Δ)
    (hd : d ≤ Real.sqrt ((8/3)*z*Δ)+(16/3)*Δ)
    (htv : tv ≤ d+|z-1|+2*Δ+Real.sqrt eta)
    (hk : k=z/t) :
    eta < 121/37800 ∧ tv <129/1000 ∧ k<251/250 := by
  have hs : Real.sqrt ((8/3)*Δ) ≤ 53/1000 := by
    have hs0 := Real.sqrt_nonneg ((8/3)*Δ)
    have hs2 := Real.sq_sqrt (show 0≤(8/3)*Δ by positivity)
    by_contra! h
    have hp:=mul_nonneg (sub_nonneg.mpr h.le) (show 0≤Real.sqrt ((8/3)*Δ)+53/1000 by positivity)
    nlinarith
  have hs2 : Real.sqrt 2 ≤ 3/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg (2:ℝ)]
  have he' : eps < 11/200 := by
    have hm:=mul_le_mul_of_nonneg_right hs2 hΔ
    linarith
  have he1 : 0 < 1-eps := by linarith
  have hη' : eta < 121/37800 := by
    have h := (le_div_iff₀ he1).mp hη
    by_contra! hh
    have hp:=mul_le_mul_of_nonneg_right (show 189/200≤1-eps by linarith) hη0
    have hp2:=mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ)≤189/200)
    have hp3:=mul_pos (sub_pos.mpr he') (show 0<11/200+eps by positivity)
    nlinarith
  have hsη : Real.sqrt eta < 57/1000 := by
    have hsη0:=Real.sqrt_nonneg eta
    have hsη2:=Real.sq_sqrt hη0
    by_contra! h
    have hp:=mul_nonneg (sub_nonneg.mpr h) (show 0≤Real.sqrt eta+57/1000 by positivity)
    nlinarith
  have hz : z≤361/360 := by linarith
  have hab : |z-1|≤1/90 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hzd : z*Δ≤(361/360)*(1/960) := by
    exact (mul_le_mul_of_nonneg_left hΔmax hz0).trans
      (mul_le_mul_of_nonneg_right hz (by norm_num))
  have hsd : Real.sqrt ((8/3)*z*Δ)≤19/360 := by
    have hr:=Real.sq_sqrt (show 0≤(8/3)*z*Δ by positivity)
    have hn:=Real.sqrt_nonneg ((8/3)*z*Δ)
    by_contra! h
    have hp:=mul_pos (sub_pos.mpr h) (show 0<Real.sqrt ((8/3)*z*Δ)+19/360 by positivity)
    nlinarith
  have hd' : d≤7/120 := by linarith
  have htv' : tv<129/1000 := by linarith
  have hk' : k<251/250 := by
    rw [hk]
    apply (div_lt_iff₀ ht0).mpr
    linarith
  exact ⟨hη',htv',hk'⟩

theorem renyi_metrics
    (Δ H eps eta t z d tv k : ℝ)
    (hΔ : 0≤Δ) (hΔmax : Δ≤1/4000)
    (hH0 : 0≤H) (hH : H≤1/4000)
    (he0 : 0≤eps) (he : eps≤Real.sqrt (6*H)+Real.sqrt 2*Δ)
    (hη0 : 0≤eta) (hη : eta≤eps^2/(1-eps))
    (ht : 1-Δ≤t) (ht0 : 0<t)
    (hz0 : 0≤z) (hzl : -24*H≤z-1) (hzu : z-1≤6*H)
    (hd : d≤Real.sqrt (6*z*H)+12*H)
    (htv : tv≤d+|z-1|+2*Δ+Real.sqrt eta)
    (hk : k=z/t) :
    eta≤1/600 ∧ tv<9/100 ∧ k<501/500 := by
  have hs : Real.sqrt (6*H)≤39/1000 := by
    have hn:=Real.sqrt_nonneg (6*H)
    have hr:=Real.sq_sqrt (show 0≤(6:ℝ)*H by positivity)
    by_contra! h
    have hp:=mul_pos (sub_pos.mpr h) (show 0<Real.sqrt (6*H)+39/1000 by positivity)
    nlinarith
  have hs2 : Real.sqrt 2≤3/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg (2:ℝ)]
  have he' : eps<1/25 := by
    have hp:=mul_le_mul_of_nonneg_right hs2 hΔ
    linarith
  have hη' : eta≤1/600 := by
    have he1 : 0<1-eps := by linarith
    have h := (le_div_iff₀ he1).mp hη
    by_contra! hh
    have hp:=mul_le_mul_of_nonneg_right (show 24/25≤1-eps by linarith) hη0
    have hp2:=mul_lt_mul_of_pos_right hh (by norm_num : (0:ℝ)<24/25)
    have hp3:=mul_pos (sub_pos.mpr he') (show 0<1/25+eps by positivity)
    nlinarith
  have hsη : Real.sqrt eta<41/1000 := by
    have hr:=Real.sq_sqrt hη0
    by_contra! h
    have hp:=mul_nonneg (sub_nonneg.mpr h) (show 0≤Real.sqrt eta+41/1000 by positivity)
    nlinarith
  have hz : z≤2003/2000 := by linarith
  have hab : |z-1|≤3/500 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hzd : z*H≤(2003/2000)*(1/4000) := by
    exact (mul_le_mul_of_nonneg_left hH hz0).trans
      (mul_le_mul_of_nonneg_right hz (by norm_num))
  have hsd : Real.sqrt (6*z*H)<39/1000 := by
    have hr:=Real.sq_sqrt (show 0≤(6:ℝ)*z*H by positivity)
    by_contra! h
    have hp:=mul_nonneg (sub_nonneg.mpr h) (show 0≤Real.sqrt (6*z*H)+39/1000 by positivity)
    nlinarith
  have hd' : d<21/500 := by linarith
  have htv' : tv<9/100 := by linarith
  have hk' : k<501/500 := by rw [hk]; apply (div_lt_iff₀ ht0).mpr; linarith
  exact ⟨hη',htv',hk'⟩

end
end F16
