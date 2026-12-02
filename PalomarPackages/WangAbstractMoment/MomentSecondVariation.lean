module
public import MomentStationaryData
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
namespace WangMomentSharp
open Set Finset Filter Topology Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {k:ℕ} {τ:I} {x:I→ℝ}

lemma localMax_second_nonpos {f:ℝ→ℝ}{t:ℝ}(hM:IsLocalMax f t)(hc:ContinuousAt f t):
    deriv (deriv f) t≤0:=by
  by_contra! hp
  have hm:=isLocalMin_of_deriv_deriv_pos hp hM.deriv_eq_zero hc
  have he:f=ᶠ[𝓝 t](fun _=>f t):=by
    filter_upwards [hM,hm] with u h1 h2
    exact le_antisymm h1 h2
  have hder:=he.deriv.deriv_eq
  simp at hder
  linarith

def lagMerit (τ:I)(c:ℝ)(lam:Fin k→ℝ)(z:I→ℝ):ℝ:=
    merit τ c z-∑j,lam j*(∑i,z i^(2*j.val+3))

def lagSpeed (τ:I)(c:ℝ)(h:ℝ[X])(x v:I→ℝ):ℝ:=
    (2*x τ-1)*v τ-∑i,Rval c h (x i)*v i

lemma merit_hasDerivAt_at (τ:I)(c:ℝ)(z:ℝ→I→ℝ)(t:ℝ)(v:I→ℝ)
    (hD:∀i,HasDerivAt (fun u=>z u i) (v i) t):
    HasDerivAt (fun u=>merit τ c (z u)) (firstForm τ c (z t) v) t:=by
  have htop:=(hD τ).mul ((hD τ).sub_const 1)
  have hsq:HasDerivAt (fun u=>momentSquareSum (z u)) (∑i,2*z t i*v i) t:=by
    unfold momentSquareSum
    apply HasDerivAt.fun_sum
    intro i _
    convert (hD i).pow 2 using 1
    norm_num
  unfold merit firstForm
  convert htop.sub (hsq.const_mul c) using 1
  rw [show (∑i,2*z t i*v i)=2*(∑i,z t i*v i) by simp [Finset.mul_sum,mul_assoc]]
  ring

lemma lagMerit_hasDerivAt (τ:I)(c:ℝ)(lam:Fin k→ℝ)(hc:c≠0)
    (z:ℝ→I→ℝ)(t:ℝ)(v:I→ℝ)(hD:∀i,HasDerivAt (fun u=>z u i) (v i) t):
    HasDerivAt (fun u=>lagMerit τ c lam (z u))
      (lagSpeed τ c (multiplierPoly lam c) (z t) v) t:=by
  have hM:HasDerivAt (fun u=>∑j,lam j*(∑i,z u i^(2*j.val+3)))
      (∑j,lam j*(∑i,((2*j.val+3:ℕ):ℝ)*z t i^(2*j.val+2)*v i)) t:=by
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro i _
    convert (hD i).pow (2*j.val+3) using 1
    simp [show 2*j.val+3-1=2*j.val+2 by omega]
  unfold lagMerit lagSpeed
  convert (merit_hasDerivAt_at τ c z t v hD).sub hM using 1
  unfold firstForm Rval
  simp_rw [multiplierPoly_R lam c _ hc,add_mul]
  rw [Finset.sum_add_distrib]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=(Finset.univ:Finset (Fin k)))]
  simp_rw [mul_assoc,←Finset.mul_sum]
  ring

lemma Rval_hasDerivAt (c:ℝ)(h:ℝ[X])(z:ℝ→ℝ)(t v:ℝ)(hz:HasDerivAt z v t):
    HasDerivAt (fun u=>Rval c h (z u))
      (2*c*(1-2*z t*h.derivative.eval ((z t)^2))*v) t:=by
  have h1:= (h.hasDerivAt ((z t)^2)).comp t (hz.pow 2)
  unfold Rval
  convert (hz.sub h1).const_mul (2*c) using 1
  norm_num
  ring

/-- Exact second variation of the Lagrangian along an actual smooth curve;
the fixed boundary and stationarity eliminate every acceleration. -/
theorem optimizer_hessian (hx:MomentOptimizer k τ x)(hc:0<momentObjective τ x)
    (lam:Fin k→ℝ)(H:MomentStationaryData k τ x (multiplierPoly lam (momentObjective τ x)))
    (v:I→ℝ)(hv:freeTangent x v)(hm:∀j:Fin k,∑i,x i^(2*j.val+2)*v i=0):
    2*(v τ)^2≤∑i,2*momentObjective τ x*(1-2*x i*
      (multiplierPoly lam (momentObjective τ x)).derivative.eval (x i^2))*(v i)^2:=by
  classical
  let c:=momentObjective τ x
  let h:=multiplierPoly lam c
  obtain ⟨z,hz,hC,hD,hfix,hfeas⟩:=exists_tangent_curve hx.1 (optimizer_top hx) H.top v hv hm
  let f:ℝ→ℝ:=fun t=>lagMerit τ c lam (z t)
  let zp:ℝ→I→ℝ:=fun t i=>deriv (fun s=>z s i) t
  let d:I→ℝ:=fun i=>deriv (deriv (fun s=>z s i)) 0
  have hzpi(i:I):zp 0 i=v i:=(hD i).deriv
  have hdd(i:I):HasDerivAt (fun t=>zp t i) (d i) 0:=by
    have Hc:ContDiffAt ℝ 1 (deriv (fun t=>z t i)) 0:=
      (contDiffAt_pi.mp hC i).derivWithin (by norm_num)
    exact (Hc.differentiableAt (by norm_num)).hasDerivAt
  have hfeasLag:∀ᶠ t in 𝓝 (0:ℝ),f t=merit τ c (z t):=by
    filter_upwards [hfeas] with t ht
    unfold f lagMerit
    simp [ht.2.2.2]
  have h0:f 0=0:=by
    rw [hfeasLag.self_of_nhds,hz,merit_eq_zero hx.1]
  have hMax:IsLocalMax f 0:=by
    filter_upwards [hfeas,hfeasLag] with t ht he
    rw [h0,he]
    exact merit_nonpos hx _ ht
  have hcont:ContinuousAt f 0:=by
    exact (merit_hasDerivAt τ c z x v hz hD).continuousAt.congr_of_eventuallyEq hfeasLag
  have hddNonpos:=localMax_second_nonpos hMax hcont
  have hnear:∀ᶠ t in 𝓝 (0:ℝ),∀i,HasDerivAt (fun u=>z u i) (zp t i) t:=by
    filter_upwards [hC.eventually (by norm_num)] with t ht i
    exact ((contDiffAt_pi.mp ht i).differentiableAt (by norm_num)).hasDerivAt
  have hder:deriv f=ᶠ[𝓝 (0:ℝ)] (fun t=>lagSpeed τ c h (z t) (zp t)):=by
    filter_upwards [hnear] with t ht
    exact (lagMerit_hasDerivAt τ c lam (ne_of_gt hc) z t (zp t) ht).deriv
  rw [hder.deriv_eq] at hddNonpos
  let slope:=fun i=>2*c*(1-2*x i*h.derivative.eval (x i^2))
  have hS:HasDerivAt (fun t=>lagSpeed τ c h (z t) (zp t))
      (2*(v τ)^2+(2*x τ-1)*d τ-(∑i,((slope i)*(v i)^2+Rval c h (x i)*d i))) 0:=by
    have ht1:=((hD τ).const_mul 2).sub_const 1
    have ht2:=ht1.mul (hdd τ)
    have hsum:HasDerivAt (fun t=>∑i,Rval c h (z t i)*zp t i)
        (∑i,(slope i*(v i)^2+Rval c h (x i)*d i)) 0:=by
      apply HasDerivAt.fun_sum
      intro i _
      have hr:=Rval_hasDerivAt c h (fun t=>z t i) 0 (v i) (hD i)
      have hh:=hr.mul (hdd i)
      rw [hz] at hh
      rw [hzpi] at hh
      convert hh using 1
      unfold slope
      ring
    unfold lagSpeed
    convert ht2.sub hsum using 1
    rw [hz,hzpi]
    ring
  rw [hS.deriv] at hddNonpos
  have hdmin(i:I)(hi:x i=-1):d i=0:=by
    have he:(fun t=>z t i)=(fun _ :ℝ=> -1):=funext (hfix i hi)
    unfold d
    simp [he]
  have hacc(i:I):Rval c h (x i)*d i=if i=τ then (2*x τ-1)*d τ else 0:=by
    by_cases hi:i=τ
    · subst i
      simp [show Rval c h (x τ)=2*x τ-1 from H.topR]
    · by_cases hb:x i=-1
      · simp [hi,hdmin i hb]
      · simp [hi,show Rval c h (x i)=0 from H.innerR i hi (lt_of_le_of_ne (hx.1.1 i) (Ne.symm hb))]
  rw [Finset.sum_add_distrib] at hddNonpos
  simp_rw [hacc] at hddNonpos
  simp only [Finset.sum_ite_eq'] at hddNonpos
  simp at hddNonpos
  exact hddNonpos

#print axioms optimizer_hessian
end
end WangMomentSharp
