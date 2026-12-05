module
public import KLRLeadingSweptBase

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset Metric InnerProductSpace MeasureTheory Filter Real
open scoped Classical BigOperators Topology ComplexConjugate
set_option maxHeartbeats 600000

theorem eventually_swept_lower {t B:ℝ}
    (ht0:0<t)(ht1:t<1)
    (a:∀n:ℕ,Fin n→ℂ)(hunit:∀n i,‖a n i‖≤1)
    (hA:∀ᶠ n : ℕ in atTop,(n:ℝ)*evalLemArea (rootPolynomial (a n)) t≤B)
    {r:ℝ}(hr0:0≤r)(hr:r<1):
    ∀ᶠ n : ℕ in atTop,∀z:ℂ,‖z‖≤r→
      t/2<‖(sweptPolynomial (a n)).eval z‖ := by
  let R:ℝ:=(1-r)/2
  let R0:ℝ:=(1+r)/2
  have hR:0<R:=by dsimp[R];linarith
  have hR0:R0<1:=by dsimp[R0];linarith
  have hR01:0<1-R0:=by linarith
  let C:ℝ:=-Real.log (1-R0)
  have hno:=eventually_no_harmonic_margin (B:=B) (R:=R) (d:=Real.log 2) (C:=C)
    ht0 ht1 hR (Real.log_pos (by norm_num)) a hunit hA
  filter_upwards [hno] with n hn
  intro z0 hz0
  by_contra! hsmall
  let Q:=sweptPolynomial (a n)
  let v:ℂ→ℝ:=fun z=>Real.log t-Real.log ‖Q.eval z‖
  have hinner (z:ℂ)(hz:z∈Metric.closedBall z0 R):‖z‖≤R0:=by
    have hdist:‖z-z0‖≤R:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
    have htri:=norm_add_le (z-z0) z0
    rw [sub_add_cancel] at htri
    dsimp[R,R0] at *
    linarith
  have hQlo (z:ℂ)(hz:z∈Metric.closedBall z0 R):
      (1-R0)^n≤‖Q.eval z‖:=sweptPolynomial_general_lower (hunit n) hR0.le (hinner z hz)
  have hQpos(z:ℂ)(hz:z∈Metric.closedBall z0 R):0<‖Q.eval z‖:=
    lt_of_lt_of_le (pow_pos hR01 _) (hQlo z hz)
  have hv:HarmonicOnNhd v (Metric.closedBall z0 R):=
    (harmonicOnNhd_const (Real.log t)).sub
      (harmonic_log_poly (fun z hz=>norm_pos_iff.mp (hQpos z hz)))
  have hz00:z0∈Metric.closedBall z0 R:=Metric.mem_closedBall_self hR.le
  have ha0:Real.log 2≤v z0:=by
    have hk:‖Q.eval z0‖≤t/2:=hsmall
    have hlog:=Real.log_le_log (mul_pos (by norm_num : (0:ℝ)<2) (hQpos z0 hz00))
      (show 2*‖Q.eval z0‖≤t by linarith)
    rw [Real.log_mul (by norm_num) (hQpos z0 hz00).ne'] at hlog
    dsimp[v]
    linarith
  have hM (z:ℂ)(hz:z∈Metric.closedBall z0 R):v z≤C*(n:ℝ):=by
    have hlo:=Real.log_le_log (pow_pos hR01 n) (hQlo z hz)
    rw [Real.log_pow] at hlo
    have ht:Real.log t≤0:=Real.log_nonpos ht0.le ht1.le
    dsimp[v,C]
    linarith
  have hs(z:ℂ)(hz:z∈Metric.closedBall z0 R)(hzv:0<v z):
      z∈evalLemSet (rootPolynomial (a n)) t:=by
    have hl:‖Q.eval z‖<t:=(Real.log_lt_log_iff (hQpos z hz) ht0).mp (sub_pos.mp hzv)
    exact (root_le_swept (hunit n) ((hinner z hz).trans hR0.le)).trans_lt hl
  exact hn ⟨v,z0,hv,ha0,hM,hs⟩

theorem eventually_swept_upper {t B:ℝ}
    (ht0:0<t)(ht1:t<1)
    (a:∀n:ℕ,Fin n→ℂ)(hunit:∀n i,‖a n i‖≤1)
    (hA:∀ᶠ n : ℕ in atTop,(n:ℝ)*evalLemArea (rootPolynomial (a n)) t≤B)
    {r:ℝ}(hr0:0≤r)(hr:r<1):
    ∃D:ℝ,0<D∧∀ᶠ n : ℕ in atTop,∀z:ℂ,‖z‖≤r→
      ‖(sweptPolynomial (a n)).eval z‖≤D := by
  let R:ℝ:=(1+r)/2
  have hR:0<R:=by dsimp[R];linarith
  have hR1:R<1:=by dsimp[R];linarith
  have hrR:r<R:=by dsimp[R];linarith
  let C:=R^2/(R-r)^2
  let D:=Real.exp (C*(-Real.log (t/2))+Real.log (t/2))
  refine ⟨D,Real.exp_pos _,?_⟩
  have hn:=eventually_swept_lower ht0 ht1 a hunit hA hR.le hR1
  filter_upwards [hn] with n hn
  intro z hz
  let Q:=sweptPolynomial (a n)
  let v:ℂ→ℝ:=fun z=>Real.log ‖Q.eval z‖-Real.log (t/2)
  have hQlo (z:ℂ)(hz:z∈Metric.closedBall 0 R):t/2<‖Q.eval z‖:=
    hn z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
  have hQpos(z:ℂ)(hz:z∈Metric.closedBall 0 R):0<‖Q.eval z‖:=
    lt_trans (by positivity) (hQlo z hz)
  have hv:HarmonicOnNhd v (Metric.closedBall 0 R):=
    (harmonic_log_poly (fun z hz=>norm_pos_iff.mp (hQpos z hz))).sub
      (harmonicOnNhd_const (Real.log (t/2)))
  have hpos (z:ℂ)(hz:z∈Metric.closedBall 0 R):0≤v z:=by
    exact sub_nonneg.mpr (Real.log_le_log (by positivity) (hQlo z hz).le)
  have hvc:v 0=-(Real.log (t/2)):=by simp [v,Q]
  have hh:=harmonic_harnack_compact hR hrR hr0 hv hpos hz
  change v z≤C*v 0 at hh
  rw [hvc] at hh
  have hzR:z∈Metric.closedBall 0 R:=by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hz.trans hrR.le
  have hlog:Real.log ‖Q.eval z‖≤C*(-Real.log (t/2))+Real.log (t/2):=by
    dsimp[v] at hh
    linarith
  have hfinal:=Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (hQpos z hzR)] at hfinal
  exact hfinal

/-- Every root, not just most roots, approaches the unit circle at
bounded scaled subunit area. -/
theorem leading_roots_outward {t B:ℝ}
    (ht0:0<t)(ht1:t<1)
    (a:∀n:ℕ,Fin n→ℂ)(hunit:∀n i,‖a n i‖≤1)
    (hA:∀ᶠ n : ℕ in atTop,(n:ℝ)*evalLemArea (rootPolynomial (a n)) t≤B)
    {r:ℝ}(hr0:0≤r)(hr:r<1):
    ∀ᶠ n : ℕ in atTop,∀i:Fin n,r<‖a n i‖ := by
  let R:ℝ:=(1+r)/2
  have hR:0<R:=by dsimp[R];linarith
  have hR1:R<1:=by dsimp[R];linarith
  have hrR:r<R:=by dsimp[R];linarith
  obtain ⟨D,hD,hup⟩:=eventually_swept_upper ht0 ht1 a hunit hA hR.le hR1
  let δ:ℝ:=min ((R-r)/2) (t*(1-R)/(2*D))
  have hδ:0<δ:=by
    exact lt_min (by linarith) (div_pos (mul_pos ht0 (sub_pos.mpr hR1)) (by positivity))
  have hδ1:δ≤(R-r)/2:=min_le_left _ _
  have hδ2:δ≤t*(1-R)/(2*D):=min_le_right _ _
  obtain ⟨N,hN⟩:=exists_nat_gt (B/(Real.pi*δ^2))
  have hNb:B<(N:ℝ)*(Real.pi*δ^2):=(div_lt_iff₀ (by positivity)).mp hN
  filter_upwards [hA,hup,eventually_ge_atTop N] with n hnA hnU hnN
  intro i
  by_contra! hi
  have hball:Metric.ball (a n i) δ⊆evalLemSet (rootPolynomial (a n)) t:=by
    intro z hz
    have hdist:‖z-a n i‖<δ:=by simpa only [Metric.mem_ball,dist_eq_norm] using hz
    have htri:=norm_add_le (z-a n i) (a n i)
    rw [sub_add_cancel] at htri
    have hzR:‖z‖≤R:=by linarith
    have hprod:=root_le_swept_single (hunit n) i (hzR.trans hR1.le)
    have hfactor:1-R≤‖1-conj (a n i)*z‖:=by
      have hh:=reflection_norm_lower (a:=a n i) (z:=z)
      have hm:=mul_le_mul_of_nonneg_right (hunit n i) (norm_nonneg z)
      linarith
    have hlow:=mul_le_mul_of_nonneg_left hfactor (norm_nonneg ((rootPolynomial (a n)).eval z))
    have hhigh:=mul_le_mul_of_nonneg_left (hnU z hzR) (norm_nonneg (z-a n i))
    have hδD:δ*D≤t*(1-R)/2:=by
      have hh:δ*(2*D)≤t*(1-R):=(le_div_iff₀ (by positivity)).mp hδ2
      linarith
    have hf:=mul_lt_mul_of_pos_right hdist hD
    have hp:‖(rootPolynomial (a n)).eval z‖*(1-R)<t*(1-R):=by
      have h:=hlow.trans (hprod.trans hhigh)
      nlinarith only [h,hf,hδD,mul_pos ht0 (show 0<1-R by linarith)]
    exact lt_of_mul_lt_mul_right hp (by linarith)
  have har:=ball_area_lower hδ.le hball (evalLemSet_disk_finite (hunit n) ht1.le)
  have hcast:(N:ℝ)≤n:=by exact_mod_cast hnN
  have hlow:=mul_le_mul_of_nonneg_right hcast (show 0≤Real.pi*δ^2 by positivity)
  have hhigh:=mul_le_mul_of_nonneg_left har (show (0:ℝ)≤n by positivity)
  exact (not_lt_of_ge (hlow.trans (hhigh.trans hnA))) hNb

#print axioms eventually_swept_lower
#print axioms leading_roots_outward
end KLR2025
