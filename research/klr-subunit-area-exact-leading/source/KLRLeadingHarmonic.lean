module
public import KLRLeadingSwept

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset Metric InnerProductSpace MeasureTheory Filter Real
open scoped Classical BigOperators Topology
set_option maxHeartbeats 600000

/-- Lower bound for the actual polynomial modulus on a disk avoiding
all roots by a fixed positive distance. -/
theorem rootPolynomial_fixed_distance_lower {n:ℕ}{a:Fin n→ℂ}{z:ℂ}{d:ℝ}
    (hd:0≤d)(h:∀i,d≤‖z-a i‖):
    d^n≤‖(rootPolynomial a).eval z‖ := by
  rw [rootPolynomial_norm]
  calc
    _=∏i:Fin n,d:=by simp
    _≤_:=Finset.prod_le_prod₀ (fun _ _=>hd) (fun i _=>h i)

/-- At bounded scaled area every smaller sublevel is eventually
excluded from each strict compact subdisk of the unit disk. -/
theorem leading_compact_exclusion {t B:ℝ}
    (ht0:0<t)(ht1:t<1)
    (a:∀n:ℕ,Fin n→ℂ)(hunit:∀n i,‖a n i‖≤1)
    (hA:∀ᶠ n : ℕ in atTop,(n:ℝ)*evalLemArea (rootPolynomial (a n)) t≤B)
    {r s:ℝ}(hr:0<r)(hr1:r<1)(hs:0<s)(hst:s<t):
    ∀ᶠ n : ℕ in atTop,∀z:ℂ,‖z‖≤r→s<‖(rootPolynomial (a n)).eval z‖ := by
  let R:ℝ:=(1+r)/2
  let d:ℝ:=(R-r)/2
  have hR:0<R:=by dsimp[R];linarith
  have hR1:R<1:=by dsimp[R];linarith
  have hd:0<d:=by dsimp[d,R];linarith
  have hd1:d≤1:=by dsimp[d,R];linarith
  let C:ℝ:=-Real.log d
  let A:ℝ:=Real.log t-Real.log s
  have hA0:0<A:=by
    dsimp[A]
    exact sub_pos.mpr (Real.log_lt_log hs hst)
  have hroot:=leading_roots_outward ht0 ht1 a hunit hA hR.le hR1
  have hno:=eventually_no_harmonic_margin (B:=B) (R:=d) (d:=A) (C:=C)
    ht0 ht1 hd hA0 a hunit hA
  filter_upwards [hroot,hno] with n hnRoot hnNo
  intro z0 hz0
  by_contra! hsmall
  let P:=rootPolynomial (a n)
  let v:ℂ→ℝ:=fun z=>Real.log t-Real.log ‖P.eval z‖
  have hdist (z:ℂ)(hz:z∈Metric.closedBall z0 d)(i:Fin n):d≤‖z-a n i‖:=by
    have hzz:‖z-z0‖≤d:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
    have htri1:=norm_add_le (z-z0) z0
    rw [sub_add_cancel] at htri1
    have htri2:=norm_add_le (a n i-z) z
    rw [sub_add_cancel,norm_sub_rev (a n i) z] at htri2
    have hi:=hnRoot i
    dsimp[d] at *
    linarith
  have hlo (z:ℂ)(hz:z∈Metric.closedBall z0 d):d^n≤‖P.eval z‖:=
    rootPolynomial_fixed_distance_lower hd.le (hdist z hz)
  have hp0 (z:ℂ)(hz:z∈Metric.closedBall z0 d):0<‖P.eval z‖:=
    lt_of_lt_of_le (pow_pos hd _) (hlo z hz)
  have hv:HarmonicOnNhd v (Metric.closedBall z0 d):=
    (harmonicOnNhd_const (Real.log t)).sub
      (harmonic_log_poly (fun z hz=>norm_pos_iff.mp (hp0 z hz)))
  have hz00:z0∈Metric.closedBall z0 d:=Metric.mem_closedBall_self hd.le
  have hvc:A≤v z0:=by
    have hh:=Real.log_le_log (hp0 z0 hz00) (show ‖P.eval z0‖≤s from hsmall)
    dsimp[A,v]
    linarith
  have hM(z:ℂ)(hz:z∈Metric.closedBall z0 d):v z≤C*(n:ℝ):=by
    have hh:=Real.log_le_log (pow_pos hd n) (hlo z hz)
    rw [Real.log_pow] at hh
    have ht:Real.log t≤0:=Real.log_nonpos ht0.le ht1.le
    dsimp[v,C]
    linarith
  have hsub(z:ℂ)(hz:z∈Metric.closedBall z0 d)(hzv:0<v z):
      z∈evalLemSet P t:=
    (Real.log_lt_log_iff (hp0 z hz) ht0).mp (sub_pos.mp hzv)
  exact hnNo ⟨v,z0,hv,hvc,hM,hsub⟩

#print axioms leading_compact_exclusion
end KLR2025
