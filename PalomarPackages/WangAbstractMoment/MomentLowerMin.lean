module
public import MomentLowerDual
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section
open Polynomial Real Set MeasureTheory intervalIntegral Metric
namespace WangMomentSharp

noncomputable def coeffPoly {n:ℕ} (v:Fin (n+1)→ℝ) : ℝ[X] :=
  ∑ i:Fin (n+1), monomial i (v i)

theorem coeffPoly_coeff {n:ℕ} (v:Fin (n+1)→ℝ)(i:Fin (n+1)) :
    (coeffPoly v).coeff i=v i := by
  classical
  rw [coeffPoly,finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    have hh : (i:ℕ)≠(j:ℕ):=fun he=>hne (Fin.ext he.symm)
    rw [coeff_monomial]
    simp [hh]
  · simp

theorem coeffPoly_degree {n:ℕ} (v:Fin (n+1)→ℝ):(coeffPoly v).natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffPoly,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  simp [coeff_monomial,show j≠(i:ℕ) by have :=i.isLt;omega]

theorem coeffPoly_smul {n:ℕ}(v:Fin (n+1)→ℝ)(c:ℝ):coeffPoly (c • v)=c•coeffPoly v := by
  simp [coeffPoly,Finset.smul_sum,smul_monomial]

theorem coeffPoly_eval {n:ℕ}(v:Fin (n+1)→ℝ)(t:ℝ):
    (coeffPoly v).eval t=∑ i:Fin (n+1),v i*t^(i:ℕ):=by simp[coeffPoly,eval_finsetSum]

theorem coeffPoly_repr {n:ℕ} (p:ℝ[X]) (hp:p.natDegree≤n) :
    coeffPoly (fun i:Fin (n+1)=>p.coeff i)=p := by
  rw [coeffPoly,Fin.sum_univ_eq_sum_range (fun i:ℕ=>monomial i (p.coeff i))]
  exact (p.as_sum_range' (n+1) (by omega)).symm

theorem lowerNorm_pos {b H:ℝ} (hb:0<b)(hb1:b≤1)(hH:0≤H) {p:ℝ[X]} (hp:p≠0) :
    0<lowerNorm b H p := by
  let q:=p.comp (X^2)
  have hq:q≠0 := by
    by_cases hd:p.natDegree=0
    · rw [eq_C_of_natDegree_le_zero (by omega : p.natDegree≤0)] at hp
      have hpp:p=C (p.coeff 0):=eq_C_of_natDegree_le_zero (by omega)
      dsimp[q]
      rw [hpp, C_comp]
      exact hp
    · have hdeg:q.natDegree=p.natDegree*2:=by simp[q,natDegree_comp,natDegree_pow]
      intro he
      rw [he,natDegree_zero] at hdeg
      omega
  have hfinite:=finite_setOfPred_isRoot hq
  obtain ⟨t,ht,hnt⟩ : ∃t∈Ioo (0:ℝ) b, ¬q.IsRoot t := by
    by_contra! hn
    exact (Set.Ioo_infinite hb).not_finite (hfinite.subset hn)
  have htp:p.eval (t^2)≠0 :=by
    intro hh
    apply hnt
    simp[IsRoot,q,hh]
  have hc: Continuous (fun t:ℝ=>|p.eval (t^2)|):=(p.continuous.comp (continuous_id.pow 2)).abs
  have hleft:0<(∫ t in 0..b, |p.eval (t^2)|) :=
    intervalIntegral.integral_pos hb hc.continuousOn (fun _ _=>abs_nonneg _) ⟨t,⟨ht.1.le,ht.2.le⟩,abs_pos.mpr htp⟩
  have hright:0≤(∫ t in b..1, |p.eval (t^2)|):=integral_nonneg hb1 (fun _ _=>abs_nonneg _)
  exact add_pos_of_pos_of_nonneg hleft (mul_nonneg hH hright)

theorem lowerNorm_scale {b H c:ℝ}(hc:0≤c) (p:ℝ[X]) :
    lowerNorm b H (c•p)=c*lowerNorm b H p := by
  unfold lowerNorm
  simp_rw [eval_smul,smul_eq_mul,abs_mul,abs_of_nonneg hc,intervalIntegral.integral_const_mul]
  ring

theorem lowerNorm_continuous (n:ℕ)(b H:ℝ) :
    Continuous (fun v:(Fin (n+1)→ℝ)=>lowerNorm b H (coeffPoly v)) := by
  have hc : Continuous (Function.uncurry (fun (v:Fin (n+1)→ℝ) (t:ℝ)=>|(coeffPoly v).eval (t^2)|)) := by
    simp only [coeffPoly_eval]
    fun_prop
  exact (continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hc 0 b).add
    (continuous_const.mul (continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hc b 1))

theorem lowerLinear_continuous (n:ℕ)(a:ℝ) :
    Continuous (fun v:(Fin (n+1)→ℝ)=>lowerLinear a (coeffPoly v)) := by
  have hc : Continuous (Function.uncurry (fun (v:Fin (n+1)→ℝ) (t:ℝ)=>(coeffPoly v).eval (t^2))) := by
    simp only [coeffPoly_eval]
    fun_prop
  exact continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hc 1 a

theorem lowerNorm_coercive (n:ℕ)(b H:ℝ)(hb:0<b)(hb1:b≤1)(hH:0≤H) :
    ∃c:ℝ,0<c∧∀v:Fin (n+1)→ℝ,c*‖v‖≤lowerNorm b H (coeffPoly v) := by
  let S:= sphere (0:Fin (n+1)→ℝ) 1
  have hn:S.Nonempty := ⟨fun _=>1,by simp[S,pi_norm_const]⟩
  obtain ⟨w,hw,hm⟩:=
    (isCompact_sphere (0:Fin (n+1)→ℝ) 1).exists_isMinOn hn (lowerNorm_continuous n b H).continuousOn
  have hnorm:‖w‖=1:=by simpa[S,mem_sphere,dist_eq_norm] using hw
  have hwne:coeffPoly w≠0 := by
    intro he
    have hz:w=0:=by
      ext i
      rw [←coeffPoly_coeff w i,he]
      simp
    rw [hz,norm_zero] at hnorm
    norm_num at hnorm
  let c:=lowerNorm b H (coeffPoly w)
  have hc:0<c:=lowerNorm_pos hb hb1 hH hwne
  refine ⟨c,hc,fun v=>?_⟩
  by_cases hv:v=0
  · subst v
    simp[coeffPoly,lowerNorm]
  · let z:= ‖v‖⁻¹ • v
    have hvn:0<‖v‖:=norm_pos_iff.mpr hv
    have hz : ‖z‖=1 := by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),inv_mul_cancel₀ hvn.ne']
    have hzS:z∈S:=by simpa[S,mem_sphere,dist_eq_norm] using hz
    have hh := hm hzS
    change c≤lowerNorm b H (coeffPoly z) at hh
    rw [show coeffPoly z=‖v‖⁻¹ • coeffPoly v from coeffPoly_smul _ _,lowerNorm_scale (inv_nonneg.mpr hvn.le)] at hh
    have hh' := mul_le_mul_of_nonneg_right hh hvn.le
    rw [mul_comm (‖v‖⁻¹),mul_assoc,inv_mul_cancel₀ hvn.ne',mul_one] at hh'
    exact hh'

theorem lower_minimizer (n:ℕ)(a b H lam:ℝ)
    (hb:0<b)(hb1:b≤1)(hH:0≤H)(hlam:lam<1)
    (hdual:∀p:ℝ[X],p.natDegree≤n→|lowerLinear a p|≤lam*lowerNorm b H p) :
    ∃p:ℝ[X],p.Monic∧p.natDegree=n∧
      ∀q:ℝ[X],q.Monic→q.natDegree=n→lowerJ a b H p≤lowerJ a b H q := by
  classical
  obtain ⟨c,hc,hcare⟩:=lowerNorm_coercive n b H hb hb1 hH
  let f:=fun v:Fin (n+1)→ℝ=>lowerJ a b H (coeffPoly v)
  have hf:Continuous f:=(lowerNorm_continuous n b H).add (lowerLinear_continuous n a)
  have hlower(v:Fin (n+1)→ℝ):((1-lam)*c)*‖v‖≤f v := by
    have h := hdual (coeffPoly v) (coeffPoly_degree v)
    have hh: (1-lam)*lowerNorm b H (coeffPoly v)≤f v := by
      have := (abs_le.mp h).1
      dsimp[f,lowerJ]
      linarith
    have hhh:=mul_le_mul_of_nonneg_left (hcare v) (sub_nonneg.mpr hlam.le)
    exact (by rw[mul_assoc];exact hhh.trans hh)
  let v0:Fin (n+1)→ℝ:=fun _=>1
  have hpos : 0<(1-lam)*c :=mul_pos (sub_pos.mpr hlam) hc
  let R:=max 1 (f v0/((1-lam)*c)+1)
  let A: Set (Fin (n+1)→ℝ) := (fun v=>v (Fin.last n)) ⁻¹' {1}
  have hAc:IsClosed A:=isClosed_singleton.preimage (continuous_apply _)
  let K:=closedBall (0:Fin (n+1)→ℝ) R∩A
  have hKc:IsCompact K:=(isCompact_closedBall _ _).inter_right hAc
  have hv0:v0∈K :=by
    refine ⟨?_,rfl⟩
    simp only [mem_closedBall,dist_eq_norm,sub_zero,v0,pi_norm_const,Real.norm_eq_abs,abs_one]
    exact le_max_left _ _
  obtain ⟨v,hv,hm⟩:=hKc.exists_isMinOn ⟨v0,hv0⟩ hf.continuousOn
  have hglob(w:Fin (n+1)→ℝ)(hw:w∈A): f v≤f w := by
    by_cases hh:w∈K
    · exact hm hh
    · have hR: R<‖w‖ :=by
        apply lt_of_not_ge
        intro h
        exact hh ⟨by simpa[mem_closedBall,dist_eq_norm] using h,hw⟩
      have he:=le_max_right (1:ℝ) (f v0/((1-lam)*c)+1)
      have hlt : f v0 / ((1-lam)*c)<‖w‖:=by linarith
      have h := (div_lt_iff₀ hpos).1 hlt
      have hh1 : f v0≤((1-lam)*c)*‖w‖ := by rw [mul_comm];exact h.le
      exact (hm hv0).trans (hh1.trans (hlower w))
  let p:=coeffPoly v
  have htop:p.coeff n=1:=by
    have hh: v (Fin.last n)=1:=hv.2
    rw [←hh]
    exact coeffPoly_coeff v (Fin.last n)
  have hd:p.natDegree=n:=le_antisymm (coeffPoly_degree v) (le_natDegree_of_ne_zero (by rw[htop];norm_num))
  have hp:p.Monic:=by unfold Monic;rw [←coeff_natDegree,hd,htop]
  refine ⟨p,hp,hd,fun q hq hqd=>?_⟩
  let w:Fin (n+1)→ℝ:=fun i=>q.coeff i
  have hw:w∈A:=by
    change q.coeff n=1
    rw [←hqd,coeff_natDegree,hq]
  have hh:=hglob w hw
  change lowerJ a b H p≤lowerJ a b H (coeffPoly w) at hh
  rw [coeffPoly_repr q hqd.le] at hh
  exact hh

#print axioms lower_minimizer
end WangMomentSharp
