import RecoveredRatPlane
open scoped BigOperators Interval
open Real Set MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000
namespace FranklRecovery.Features
open Scalar Rank FranklEntropy

structure CutCell where
  a:ℝ
  b:ℝ
  f:ℝ
  bu:ℝ
  bv:ℝ
  F0:ℝ
  G0:ℝ
  cv:ℝ
  flow:Fin 14→ℝ

def CutCell.cdf (C:CutCell)(t:ℝ):ℝ:=C.F0+C.f*(t-C.a)
def CutCell.primitive (C:CutCell)(t:ℝ):ℝ:=C.G0+C.f*C.bv*(t^2-C.a^2)/2

def CutCell.rawScore (C:CutCell)(X:Profile)(t:ℝ):ℝ:=
  X.base+C.f*(1-t)*X.early+C.cdf t*(X.late+X.amp^2/2)+
    C.f*t*(1-t)*(2*C.bu*X.du-C.bu^2)+2*q*C.primitive t*X.kv-q*C.cv+
      ∑j,C.flow j*X.probes j

def CutCell.corrected (C:CutCell)(t:ℝ):Endpoint :=
  ⟨C.f*(1-t),C.cdf t,2*C.f*C.bu*t*(1-t),
    2*q*(C.primitive t-C.f*C.bv*(C.b-C.a)^2/8),
    C.f*C.bu^2*(t*(1-t)+(C.b-C.a)^2/4),q*C.cv,C.flow⟩

theorem corrected_chord (C:CutCell)(X:Profile)(t:ℝ)(ha:C.a<t ∨ C.a=t)(hb:t≤C.b)
    (hab:C.a<C.b)(hf:0≤C.f)(hu:0≤C.bu)(hv:0≤C.bv)(hdu:0≤X.du)(hkv:0≤X.kv):
    let theta:=(t-C.a)/(C.b-C.a)
    (1-theta)*(C.corrected C.a).score X+theta*(C.corrected C.b).score X≤C.rawScore X t:=by
  dsimp only
  let θ:=(t-C.a)/(C.b-C.a)
  have ha':C.a≤t:=ha.elim le_of_lt le_of_eq
  have hθ0:0≤θ:=div_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hab.le)
  have hθ1:θ≤1:=(div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hb C.a)
  have ht:t=(1-θ)*C.a+θ*C.b:=by
    unfold θ
    field_simp
    ring
  have hg:0≤θ*(1-θ):=mul_nonneg hθ0 (sub_nonneg.mpr hθ1)
  have hg':θ*(1-θ)≤1/4:=by nlinarith only [sq_nonneg (θ-1/2)]
  let w:=(C.b-C.a)^2
  have gw:0≤θ*(1-θ)*w:=mul_nonneg hg (sq_nonneg _)
  have gw':θ*(1-θ)*w≤w/4:=by
    nlinarith only [mul_le_mul_of_nonneg_right hg' (sq_nonneg (C.b-C.a))]
  have h1:0≤2*C.f*C.bu*X.du*(θ*(1-θ)*w):=by positivity
  have h2:0≤C.f*C.bu^2*(w/4-θ*(1-θ)*w):=by
    exact mul_nonneg (mul_nonneg hf (sq_nonneg _)) (sub_nonneg.mpr gw')
  have h3:0≤q*C.f*C.bv*X.kv*(w/4-θ*(1-θ)*w):=by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg q_pos.le hf) hv) hkv) (sub_nonneg.mpr gw')
  change (1-θ)*(C.corrected C.a).score X+θ*(C.corrected C.b).score X≤C.rawScore X t
  rw [ht]
  unfold CutCell.corrected Endpoint.score CutCell.rawScore CutCell.cdf CutCell.primitive
  dsimp [w] at h1 h2 h3
  nlinarith only [h1,h2,h3]

theorem rawScore_continuous (C:CutCell)(X:Profile):Continuous (C.rawScore X):=by
  unfold CutCell.rawScore CutCell.cdf CutCell.primitive
  fun_prop

theorem rankDens_sum_fin (n:ℕ)(t:ℝ): ∑i:Fin (n+1),dens n i.val t=(n+1:ℕ):=by
  rw [Fin.sum_univ_eq_sum_range (fun i=>dens n i t)]
  exact dens_sum _ _

/-- Correct endpoint lower bounds transport to a whole time cell using
the nonnegative exact Bernstein densities and their constant total. -/
theorem integrate_cell_lower (n:ℕ)(C:CutCell)(X:Fin (n+1)→Profile)(l0 l1:ℝ)
    (a0:0≤C.a)(ab:C.a<C.b)(b1:C.b≤1)
    (hf:0≤C.f)(hu:0≤C.bu)(hv:0≤C.bv)
    (hdu:∀k,0≤(X k).du)(hkv:∀k,0≤(X k).kv)
    (hL:∀k,l0≤(C.corrected C.a).score (X k))
    (hU:∀k,l1≤(C.corrected C.b).score (X k)):
    (n+1:ℕ)*(C.b-C.a)*(l0+l1)/2≤
      ∫t in C.a..C.b,∑k:Fin (n+1),dens n k.val t*C.rawScore (X k) t:=by
  let A(t:ℝ):ℝ:=(1-(t-C.a)/(C.b-C.a))*l0+(t-C.a)/(C.b-C.a)*l1
  have hA(t:ℝ)(ht:t∈Icc C.a C.b):
      A t≤C.rawScore (X (0:Fin (n+1))) t:=by
    have H0:0≤(t-C.a)/(C.b-C.a):=div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ab.le)
    have H1:(t-C.a)/(C.b-C.a)≤1:=(div_le_one (sub_pos.mpr ab)).mpr (sub_le_sub_right ht.2 C.a)
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (hL _) (sub_nonneg.mpr H1))
      (mul_le_mul_of_nonneg_left (hU _) H0)).trans
        (corrected_chord C _ t ht.1.lt_or_eq ht.2 ab hf hu hv (hdu _) (hkv _))
  have hAll(t:ℝ)(ht:t∈Icc C.a C.b)(k:Fin (n+1)):A t≤C.rawScore (X k) t:=by
    have H0:0≤(t-C.a)/(C.b-C.a):=div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ab.le)
    have H1:(t-C.a)/(C.b-C.a)≤1:=(div_le_one (sub_pos.mpr ab)).mpr (sub_le_sub_right ht.2 C.a)
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (hL k) (sub_nonneg.mpr H1))
      (mul_le_mul_of_nonneg_left (hU k) H0)).trans
        (corrected_chord C _ t ht.1.lt_or_eq ht.2 ab hf hu hv (hdu _) (hkv _))
  have point(t:ℝ)(ht:t∈Icc C.a C.b):(n+1:ℕ)*A t≤∑k:Fin (n+1),dens n k.val t*C.rawScore (X k) t:=by
    rw [←rankDens_sum_fin n t,Finset.sum_mul]
    exact Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (hAll t ht k)
      (dens_nonneg _ _ ⟨a0.trans ht.1,ht.2.trans b1⟩))
  have c1:Continuous (fun t=>(n+1:ℕ)*A t):=by unfold A;fun_prop
  have c2:Continuous (fun t=>∑k:Fin (n+1),dens n k.val t*C.rawScore (X k) t):=
    continuous_finsetSum _ (fun k _=>(dens_continuous _ _).mul (rawScore_continuous _ _))
  have H:=intervalIntegral.integral_mono_on (μ:=volume) ab.le (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _) point
  have exactA:(∫t in C.a..C.b,(n+1:ℕ)*A t)=(n+1:ℕ)*(C.b-C.a)*(l0+l1)/2:=by
    let P(t:ℝ):ℝ:=(n+1:ℕ)*(l0*(t-C.a)+(l1-l0)*(t-C.a)^2/(2*(C.b-C.a)))
    have der(t:ℝ):HasDerivAt P ((n+1:ℕ)*A t) t:=by
      unfold P A
      have h:HasDerivAt (fun t:ℝ=>t-C.a) 1 t:=(hasDerivAt_id t).sub_const _
      convert (((h.const_mul l0).add (((h.pow 2).const_mul (l1-l0)).div_const
        (2*(C.b-C.a)))).const_mul ((n+1:ℕ):ℝ)) using 1; field_simp [sub_ne_zero.mpr ab.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>der t) (c1.intervalIntegrable _ _)]
    unfold P
    field_simp
    ring
  rw [exactA] at H
  exact H

#print axioms corrected_chord
#print axioms integrate_cell_lower
end FranklRecovery.Features
