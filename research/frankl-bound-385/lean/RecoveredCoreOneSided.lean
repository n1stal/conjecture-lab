import RecoveredCoreEndpoint
import RecoveredOneSided
open Real Set
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000
namespace FranklRecovery.Features
open FranklEntropy Scalar
theorem all_core_endpoint_onesided
    (hScalar:∀(j:Fin 24)(k:Fin 23)(y:ℝ),0≤y→y≤1→
      (rowLowersData j k:ℝ)/(dotScale:ℝ)≤
        ∑i,(planesData j k).toReal.coeff (epData j).toReal i*features y i)
    (hD:∀y,0≤y→y≤1→DX y=ph y*(Q*ph y-d y))
    (hd0:∀y,0≤y→y≤1→0≤d y)(hd1:∀y,0≤y→y≤1→d y≤Q*ph y)
    (hBroad:∀y,0≤y→y≤1→binEntropy y≤4/5*ph y+27/400)
    {A:Type}[Fintype A](R:Law A)(x:A→ℝ)(hx0:∀a,0≤x a)(hx1:∀a,x a≤1)
    (hs:s0-eps≤(actualProfile R x).s)(he:z0≤(actualProfile R x).e)(j:Fin 24):
    endpointFloor j≤(epData j).toReal.score (actualProfile R x):=by
  let X:=actualProfile R x
  have ⟨p0,p1⟩:=actual_phi_core R x hx0 hx1 hBroad he
  let a(k:Fin 23):ℝ:=(planesData j k).a
  let b(k:Fin 23):ℝ:=(planesData j k).b
  have adj(k:Fin 22):b k.castSucc=a k.succ:=by
    unfold a b
    exact_mod_cast stripAdj j k
  have a0:a 0≤X.p:=by
    unfold a
    rw [stripFirst j]
    norm_num only [Rat.cast_div,Rat.cast_ofNat]
    exact p0
  have b1:X.p≤b (Fin.last 22):=by
    unfold b
    rw [stripLast j]
    exact p1
  obtain ⟨k,ha,hb⟩:=interval_chain_cover 22 a b adj X.p a0 b1
  let P:Plane:=(planesData j k).toReal
  let c:= (epData j).toReal
  obtain ⟨_,_,_,hr0,hr1,hkap,hlo,hhi,hmean,hlw⟩:=planeGuards_sound
    (planesData j k) (epData j) (guardChecks j k)
  have Q0:0≤Q:=Q_rational_bounds.1.trans Q_rational_bounds.2.1
  have hDb:=core_defect_bound R x hx0 hx1 hD hd0 hd1 (a k) (b k) ha hb ⟨Q0,Q_rational_bounds.2.2⟩
  have ⟨e0,e1⟩:=actual_entropy_bounds R x hx0 hx1
  have pl:=FranklRecovery.OneSided.plane_sound_onesided P c X ⟨hr0,hr1⟩ hlw ha hb he e1 e0 hkap hlo hhi
    ⟨Q_rational_bounds.1,Q_rational_bounds.2.1⟩ Q_rational_bounds.2.2 hDb hs hmean (FranklRecovery.OneSided.mean_prices j k)
  have hW:=weighted_plane_from_scalar P c R x ((rowLowersData j k:ℝ)/(dotScale:ℝ)) hx0 hx1 (hScalar j k)
  have H: (endpointLowers j:ℝ)/(dotScale:ℝ)≤(rowLowersData j k:ℝ)/(dotScale:ℝ):=
    div_le_div_of_nonneg_right (by exact_mod_cast lowChecks j k) (by norm_num [dotScale,coefficientScale,featureScale])
  unfold endpointFloor
  nlinarith only [H,hW,pl]

#print axioms all_core_endpoint_onesided
end FranklRecovery.Features
