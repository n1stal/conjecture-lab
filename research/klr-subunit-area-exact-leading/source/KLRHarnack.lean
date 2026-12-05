module
public import KLRPolynomialBase
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Harmonic.MeanValue

@[expose] public section
noncomputable section
namespace KLR2025
open Complex InnerProductSpace Metric Real
open scoped Classical
set_option maxHeartbeats 500000

private theorem poisson_three {c w z:ℂ} {R:ℝ} (hR:0<R)
    (hw:w∈Metric.closedBall c (R/2)) (hz:z∈Metric.sphere c R) :
    poissonKernel c w z≤3 ∧
      0<‖(z-c)-(w-c)‖:=by
  have hZ:‖z-c‖=R:=by simpa [Metric.mem_sphere,dist_eq_norm] using hz
  have hW:‖w-c‖≤R/2:=by simpa [Metric.mem_closedBall,dist_eq_norm] using hw
  let d:=‖(z-c)-(w-c)‖
  let b:=‖w-c‖
  have hb0:0≤b:=norm_nonneg _
  have hb:b≤R/2:=hW
  have htri:=norm_add_le ((z-c)-(w-c)) (w-c)
  rw [sub_add_cancel,hZ] at htri
  have hd:R-b≤d:=by dsimp[d,b];linarith
  have hd0:0<d:=by linarith
  have hsq:(R-b)^2≤d^2:=pow_le_pow_left₀ (by linarith) hd 2
  have hscalar:R^2-b^2≤3*(R-b)^2:=by
    nlinarith [mul_nonneg (show 0≤R-b by linarith) (show 0≤R-2*b by linarith)]
  refine ⟨?_,hd0⟩
  rw [poissonKernel_def,hZ]
  change (R^2-b^2)/d^2≤3
  apply (div_le_iff₀ (by positivity : 0<d^2)).mpr
  linarith

/-- The factor-three Harnack estimate on the concentric half disk,
proved directly from the pinned Poisson integral formula. -/
theorem harmonic_harnack_three {v:ℂ→ℝ} {c w:ℂ} {R:ℝ}
    (hR:0<R) (hv:HarmonicOnNhd v (Metric.closedBall c R))
    (hn:∀z∈Metric.closedBall c R,0≤v z)
    (hw:w∈Metric.closedBall c (R/2)) : v w≤3*v c := by
  have hw' : w∈Metric.ball c R:=by
    have hh:dist w c≤R/2:=Metric.mem_closedBall.mp hw
    exact Metric.mem_ball.mpr (by linarith)
  have hvc:ContinuousOn v (Metric.sphere c R):=hv.continuousOn.mono Metric.sphere_subset_closedBall
  have hkernel:ContinuousOn (poissonKernel c w) (Metric.sphere c R):=by
    have he : poissonKernel c w = (fun z : ℂ => (‖z-c‖^2-‖w-c‖^2)/‖(z-c)-(w-c)‖^2) := by
      funext z
      exact poissonKernel_def c w z
    rw [he]
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro z hz
    exact pow_ne_zero 2 ((poisson_three hR hw hz).2.ne')
  have h1:CircleIntegrable (poissonKernel c w • v) c R :=
    (hkernel.smul hvc).circleIntegrable hR.le
  have hconst : ContinuousOn (fun _ : ℂ => (3:ℝ)) (Metric.sphere c R) := continuousOn_const
  have h2:CircleIntegrable (fun z=> (3:ℝ)*v z) c R :=
    (hconst.mul hvc).circleIntegrable hR.le
  have havg:Real.circleAverage v c R=v c:=by
    exact InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by simpa only [abs_of_pos hR] using hv)
  calc
    v w=Real.circleAverage (poissonKernel c w • v) c R :=
      (hv.circleAverage_poissonKernel_smul hw').symm
    _≤Real.circleAverage (fun z=>(3:ℝ)*v z) c R:=by
      refine Real.circleAverage_mono h1 h2 (fun z hz=>?_)
      rw [abs_of_pos hR] at hz
      change poissonKernel c w z*v z≤3*v z
      exact mul_le_mul_of_nonneg_right (poisson_three hR hw hz).1 (hn z (Metric.sphere_subset_closedBall hz))
    _=3*v c:=by
      calc
        _=(3:ℝ)*Real.circleAverage v c R:=by
          simpa only [smul_eq_mul] using
            (Real.circleAverage_fun_smul (a:=(3:ℝ)) (f:=v) (c:=c) (R:=R))
        _=_:=by rw [havg]

#print axioms harmonic_harnack_three
end KLR2025
