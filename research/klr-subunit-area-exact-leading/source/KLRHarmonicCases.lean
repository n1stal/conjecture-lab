module
public import KLRReflection
public import KLRPositiveBall

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset Metric InnerProductSpace MeasureTheory
open scoped BigOperators Classical ComplexConjugate
set_option maxHeartbeats 600000

/-- Scale chosen from both the lemniscate level and the actual value at zero. -/
def klrScale {n:ℕ} (a:Fin n→ℂ) (t:ℝ) : ℝ :=
  max t ‖(rootPolynomial a).eval 0‖

theorem klrScale_bounds {n:ℕ}{a:Fin n→ℂ}{t:ℝ}
    (ht0:0<t)(ht1:t≤1)(ha:∀i,‖a i‖≤1):
    0<klrScale a t ∧ t≤klrScale a t ∧ klrScale a t≤1 ∧
      ‖(rootPolynomial a).eval 0‖≤klrScale a t := by
  unfold klrScale
  exact ⟨ht0.trans_le (le_max_left _ _),le_max_left _ _,
    max_le ht1 (rootPolynomial_zero_le_one ha),le_max_right _ _⟩

theorem klrScale_deep_eq {n:ℕ}{a:Fin n→ℂ}{t:ℝ}
    (ht0:0<t)(ht1:t≤1)(ha:∀i,‖a i‖≤1)
    {i:Fin n}(hi:‖a i‖≤klrScale a t/20):
    klrScale a t=t := by
  have h:=klrScale_bounds ht0 ht1 ha
  have h0:=rootPolynomial_zero_le_one_root ha i
  apply max_eq_left
  by_contra! hlt
  have he:klrScale a t=‖(rootPolynomial a).eval 0‖:=max_eq_right hlt.le
  linarith [hi,h.1]

/-- Uniform area transfer from a positive disk of radius proportional to t. -/
theorem klr_harmonic_area_transfer {n:ℕ}{a:Fin n→ℂ}{t R:ℝ}{v:ℂ→ℝ}{c:ℂ}
    (hn:0<n)(ht0:0<t)(ht1:t≤1)(ha:∀i,‖a i‖≤1)
    (hR:t/80≤R)(hv:HarmonicOnNhd v (Metric.closedBall c R))
    (hvc:0<v c)(hM:∀z∈Metric.closedBall c R,v z≤((n:ℝ)+1)*v c)
    (hs:∀z∈Metric.closedBall c R,0<v z→z∈evalLemSet (rootPolynomial a) t):
    Real.pi*t^2/(16777216*(n:ℝ))≤evalLemArea (rootPolynomial a) t := by
  have hR0:0<R:=lt_of_lt_of_le (by positivity) hR
  obtain ⟨x,r,hr,hrsq,hball⟩:=harmonic_positive_ball hn hR0 hv hvc hM
  have hb:Metric.ball x r⊆evalLemSet (rootPolynomial a) t:=by
    intro z hz
    exact hs z (hball hz).1 (hball hz).2
  have har:=ball_area_lower hr.le hb (evalLemSet_disk_finite ha ht1)
  have hN:(0:ℝ)<n:=by exact_mod_cast hn
  have hsq:=pow_le_pow_left₀ (show 0≤t/80 by positivity) hR 2
  have hRlo:t^2/6400≤R^2:=by linarith
  have hden:0<1024*(n:ℝ):=by positivity
  have hrad : t^2/(16777216*(n:ℝ))≤r^2 := by
    calc
      _≤t^2/(6553600*(n:ℝ)):=div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by nlinarith)
      _=(t^2/6400)/(1024*(n:ℝ)):=by ring
      _≤R^2/(1024*(n:ℝ)):=div_le_div_of_nonneg_right hRlo hden.le
      _≤_:=hrsq
  calc
    _=Real.pi*(t^2/(16777216*(n:ℝ))):=by ring
    _≤Real.pi*r^2:=mul_le_mul_of_nonneg_left hrad Real.pi_pos.le
    _≤_:=har

theorem klr_deep_lower {n:ℕ}{a:Fin n→ℂ}{t:ℝ}
    (hn:0<n)(ht0:0<t)(ht1:t≤1)(ha:∀i,‖a i‖≤1)
    (hex:∃i,‖a i‖≤klrScale a t/20):
    Real.pi*t^2/(16777216*(n:ℝ))≤evalLemArea (rootPolynomial a) t := by
  obtain ⟨i,hi⟩:=hex
  have he:=klrScale_deep_eq ht0 ht1 ha hi
  rw [he] at hi
  let R:=t/40
  let f:=sweptPolynomial a
  let v:ℂ→ℝ:=fun z=>Real.log 5-Real.log ‖f.eval z‖
  have hR:t/80≤R:=by dsimp[R];linarith
  have hf (z:ℂ)(hz:z∈Metric.closedBall 0 R):
      (1/2:ℝ)^n≤‖f.eval z‖:=by
    have hnz:‖z‖≤R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
    exact sweptPolynomial_lower ha (by dsimp[R] at hnz;linarith)
  have hf0 (z:ℂ)(hz:z∈Metric.closedBall 0 R):0<‖f.eval z‖:=
    lt_of_lt_of_le (by positivity) (hf z hz)
  have hv:HarmonicOnNhd v (Metric.closedBall 0 R):=
    (harmonicOnNhd_const (Real.log 5)).sub
      (harmonic_log_poly (fun z hz=>norm_pos_iff.mp (hf0 z hz)))
  have hvc:v 0=Real.log 5:=by simp [v,f]
  have hlog5:0<Real.log 5:=Real.log_pos (by norm_num)
  have hlogs:Real.log 2≤Real.log 5:=Real.log_le_log (by norm_num) (by norm_num)
  have hM (z:ℂ)(hz:z∈Metric.closedBall 0 R):v z≤((n:ℝ)+1)*v 0:=by
    have hl:=Real.log_le_log (show 0<(1/2:ℝ)^n by positivity) (hf z hz)
    rw [Real.log_pow,show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,Real.log_inv] at hl
    rw [hvc]
    dsimp[v]
    linarith [mul_le_mul_of_nonneg_left hlogs (show (0:ℝ)≤n by positivity)]
  have hs (z:ℂ)(hz:z∈Metric.closedBall 0 R)(hzv:0<v z):
      z∈evalLemSet (rootPolynomial a) t:=by
    have hnz:‖z‖≤t/40:=by simpa [R,Metric.mem_closedBall,dist_zero_right] using hz
    have hm:=swept_deep_margin ht0 ht1 ha hi hnz
    have hnorm:‖f.eval z‖<5:=
      (Real.log_lt_log_iff (hf0 z hz) (by norm_num)).mp (sub_pos.mp hzv)
    change ‖(rootPolynomial a).eval z‖<t
    have hh:=mul_lt_mul_of_pos_left hnorm (show 0<t/5 by positivity)
    dsimp[f] at hh
    linarith
  exact klr_harmonic_area_transfer hn ht0 ht1 ha hR hv (hvc.symm ▸ hlog5) hM hs

/-- With no central zero, logs of actual polynomial moduli have bounded
oscillation around a suitably deep sublevel point near zero. -/
theorem rootPolynomial_local_lower {n:ℕ}{a:Fin n→ℂ}{B:ℝ}
    (hB:0<B)(hroot:∀i,B/20<‖a i‖){z0 z:ℂ}
    (hz0:‖z0‖≤B/40)(hz:dist z z0≤B/80):
    0<‖(rootPolynomial a).eval z0‖ ∧
      (1/2:ℝ)^n*‖(rootPolynomial a).eval z0‖≤‖(rootPolynomial a).eval z‖ := by
  have hdist(i:Fin n):B/40<‖z0-a i‖:=by
    have htri:=norm_add_le (a i-z0) z0
    rw [sub_add_cancel,norm_sub_rev (a i) z0] at htri
    linarith [hroot i]
  have hfactor(i:Fin n):(1/2:ℝ)*‖z0-a i‖≤‖z-a i‖:=by
    have htri:=norm_add_le (z0-z) (z-a i)
    have he:z0-z+(z-a i)=z0-a i:=by ring
    rw [he,norm_sub_rev z0 z] at htri
    have hz' : ‖z-z0‖≤B/80:=by simpa only [dist_eq_norm] using hz
    linarith [hdist i]
  rw [rootPolynomial_norm,rootPolynomial_norm]
  refine ⟨Finset.prod_pos (fun i _=>lt_trans (by positivity) (hdist i)),?_⟩
  calc
    _=∏i:Fin n,(1/2:ℝ)*‖z0-a i‖:=by
      rw [Finset.prod_mul_distrib];simp
    _≤_:=Finset.prod_le_prod₀ (fun i _=>by positivity) (fun i _=>hfactor i)

/-- The second harmonic regime: no deep root, but a point of actual
modulus at most t/2 close to the origin. -/
theorem klr_deep_value_lower {n:ℕ}{a:Fin n→ℂ}{t:ℝ}
    (hn:0<n)(ht0:0<t)(ht1:t≤1)(ha:∀i,‖a i‖≤1)
    (hroot:∀i,klrScale a t/20<‖a i‖)
    {z0:ℂ}(hz0:‖z0‖≤klrScale a t/40)
    (hdeep:‖(rootPolynomial a).eval z0‖≤t/2):
    Real.pi*t^2/(16777216*(n:ℝ))≤evalLemArea (rootPolynomial a) t := by
  let B:=klrScale a t
  let R:=B/80
  let P:=rootPolynomial a
  let v:ℂ→ℝ:=fun z=>Real.log t-Real.log ‖P.eval z‖
  have hB:=klrScale_bounds ht0 ht1 ha
  have hR:t/80≤R:=by dsimp[R,B];linarith [hB.2.1]
  have hlocal(z:ℂ)(hz:z∈Metric.closedBall z0 R):
      0<‖P.eval z0‖ ∧ (1/2:ℝ)^n*‖P.eval z0‖≤‖P.eval z‖:=
    rootPolynomial_local_lower hB.1 hroot hz0 (Metric.mem_closedBall.mp hz)
  have h0:0<‖P.eval z0‖:=(hlocal z0 (Metric.mem_closedBall_self (by linarith))).1
  have hf0(z:ℂ)(hz:z∈Metric.closedBall z0 R):0<‖P.eval z‖:=
    lt_of_lt_of_le (by positivity) (hlocal z hz).2
  have hv:HarmonicOnNhd v (Metric.closedBall z0 R):=
    (harmonicOnNhd_const (Real.log t)).sub
      (harmonic_log_poly (fun z hz=>norm_pos_iff.mp (hf0 z hz)))
  have hvc:Real.log 2≤v z0:=by
    have hp:‖P.eval z0‖≤t/2:=hdeep
    have hlog:=Real.log_le_log (show 0<2*‖P.eval z0‖ by positivity)
      (show 2*‖P.eval z0‖≤t by linarith)
    rw [Real.log_mul (by norm_num) h0.ne'] at hlog
    dsimp[v]
    linarith
  have hvc0:0<v z0:=lt_of_lt_of_le (Real.log_pos (by norm_num)) hvc
  have hM(z:ℂ)(hz:z∈Metric.closedBall z0 R):v z≤((n:ℝ)+1)*v z0:=by
    have h:=Real.log_le_log (show 0<(1/2:ℝ)^n*‖P.eval z0‖ by positivity) (hlocal z hz).2
    rw [Real.log_mul (by positivity : (1/2:ℝ)^n≠0) h0.ne',
      Real.log_pow,show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,Real.log_inv] at h
    have hs:=mul_le_mul_of_nonneg_left hvc (show (0:ℝ)≤n by positivity)
    dsimp[v] at h hs ⊢
    linarith
  have hs(z:ℂ)(hz:z∈Metric.closedBall z0 R)(hzv:0<v z):
      z∈evalLemSet P t:=
    (Real.log_lt_log_iff (hf0 z hz) ht0).mp (sub_pos.mp hzv)
  exact klr_harmonic_area_transfer hn ht0 ht1 ha hR hv hvc0 hM hs

#print axioms klr_deep_lower
#print axioms klr_deep_value_lower
end KLR2025
