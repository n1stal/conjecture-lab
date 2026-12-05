module
public import KLRLeadingGrowth

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset Metric InnerProductSpace MeasureTheory Filter Real
open scoped Classical BigOperators Topology ComplexConjugate
set_option maxHeartbeats 600000

/-- The actual reflected product is zero-free on every strict compact
subdisk, and bounds the true polynomial by reflection. -/
theorem sweptPolynomial_general_lower {n:ℕ}{a:Fin n→ℂ}
    (ha:∀i,‖a i‖≤1) {R:ℝ}(hR:R≤1){z:ℂ}(hz:‖z‖≤R):
    (1-R)^n≤‖(sweptPolynomial a).eval z‖ := by
  rw [sweptPolynomial_norm]
  calc
    _=∏i:Fin n,(1-R):=by simp
    _≤_:=by
      apply Finset.prod_le_prod₀
      · intro i hi
        linarith
      · intro i hi
        have hh:=reflection_norm_lower (a:=a i) (z:=z)
        have hm:=mul_le_mul_of_nonneg_right (ha i) (norm_nonneg z)
        linarith

theorem root_le_swept {n:ℕ}{a:Fin n→ℂ}(ha:∀i,‖a i‖≤1)
    {z:ℂ}(hz:‖z‖≤1):
    ‖(rootPolynomial a).eval z‖≤‖(sweptPolynomial a).eval z‖ := by
  rw [rootPolynomial_norm,sweptPolynomial_norm]
  exact Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
    (fun i _=>reflection_norm_le (ha i) hz)

theorem root_le_swept_single {n:ℕ}{a:Fin n→ℂ}(ha:∀i,‖a i‖≤1)
    (i:Fin n){z:ℂ}(hz:‖z‖≤1):
    ‖(rootPolynomial a).eval z‖*‖1-conj (a i)*z‖≤
      ‖z-a i‖*‖(sweptPolynomial a).eval z‖ := by
  rw [rootPolynomial_norm,sweptPolynomial_norm]
  rw [←Finset.mul_prod_erase Finset.univ (fun j=>‖z-a j‖) (Finset.mem_univ i),
    ←Finset.mul_prod_erase Finset.univ (fun j=>‖1-conj (a j)*z‖) (Finset.mem_univ i)]
  have hrest:(∏j∈Finset.univ.erase i,‖z-a j‖)≤
      ∏j∈Finset.univ.erase i,‖1-conj (a j)*z‖:=by
    exact Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
      (fun j _=>reflection_norm_le (ha j) hz)
  calc
    _=(‖z-a i‖*‖1-conj (a i)*z‖)*(∏j∈Finset.univ.erase i,‖z-a j‖):=by ring
    _≤(‖z-a i‖*‖1-conj (a i)*z‖)*(∏j∈Finset.univ.erase i,‖1-conj (a j)*z‖):=
      mul_le_mul_of_nonneg_left hrest (by positivity)
    _=_:=by ring

/-- A compact-radius positive harmonic bound, using the actual Poisson
formula and a coarse explicit kernel estimate. -/
theorem harmonic_harnack_compact {v:ℂ→ℝ}{R r:ℝ}{w:ℂ}
    (hR:0<R)(hr:r<R)(hr0:0≤r)
    (hv:HarmonicOnNhd v (Metric.closedBall 0 R))
    (hn:∀z∈Metric.closedBall 0 R,0≤v z)(hw:‖w‖≤r):
    v w≤(R^2/(R-r)^2)*v 0 := by
  let C:=R^2/(R-r)^2
  have hw':w∈Metric.ball 0 R:=by
    rw [Metric.mem_ball,dist_zero_right]
    exact hw.trans_lt hr
  have hk(z:ℂ)(hz:z∈Metric.sphere 0 R):
      poissonKernel 0 w z≤C ∧ 0<‖(z-0)-(w-0)‖:=by
    have hZ:‖z‖=R:=by simpa [Metric.mem_sphere,dist_zero_right] using hz
    have htri:=norm_add_le (z-w) w
    rw [sub_add_cancel,hZ] at htri
    have hd:R-r≤‖z-w‖:=by linarith
    have hd0:0<‖z-w‖:=lt_of_lt_of_le (by linarith) hd
    refine ⟨?_,by simpa using hd0⟩
    simp only [poissonKernel_def,sub_zero,hZ]
    have hden:(R-r)^2≤‖z-w‖^2:=pow_le_pow_left₀ (by linarith) hd 2
    calc
      _≤R^2/‖z-w‖^2:=div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖w‖]) (by positivity)
      _≤C:=div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) hden
  have hvc:ContinuousOn v (Metric.sphere 0 R):=hv.continuousOn.mono Metric.sphere_subset_closedBall
  have hkernel:ContinuousOn (poissonKernel 0 w) (Metric.sphere 0 R):=by
    have he:poissonKernel 0 w=(fun z:ℂ=>(‖z-0‖^2-‖w-0‖^2)/‖(z-0)-(w-0)‖^2):=by
      funext z
      exact poissonKernel_def 0 w z
    rw [he]
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro z hz
    exact pow_ne_zero 2 ((hk z hz).2.ne')
  have h1:CircleIntegrable (poissonKernel 0 w • v) 0 R:=
    (hkernel.smul hvc).circleIntegrable hR.le
  have hconst:ContinuousOn (fun _ : ℂ=>C) (Metric.sphere 0 R):=continuousOn_const
  have h2:CircleIntegrable (fun z=>C*v z) 0 R:=(hconst.mul hvc).circleIntegrable hR.le
  have havg:Real.circleAverage v 0 R=v 0:=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by simpa only [abs_of_pos hR] using hv)
  calc
    _=Real.circleAverage (poissonKernel 0 w • v) 0 R:=(hv.circleAverage_poissonKernel_smul hw').symm
    _≤Real.circleAverage (fun z=>C*v z) 0 R:=by
      refine Real.circleAverage_mono h1 h2 (fun z hz=>?_ )
      rw [abs_of_pos hR] at hz
      change poissonKernel 0 w z*v z≤C*v z
      exact mul_le_mul_of_nonneg_right (hk z hz).1 (hn z (Metric.sphere_subset_closedBall hz))
    _=C*v 0:=by
      calc
        _=C*Real.circleAverage v 0 R:=by
          simpa only [smul_eq_mul] using (Real.circleAverage_fun_smul (a:=C) (f:=v) (c:=0) (R:=R))
        _=_:=by rw [havg]

#print axioms sweptPolynomial_general_lower
#print axioms harmonic_harnack_compact
end KLR2025
