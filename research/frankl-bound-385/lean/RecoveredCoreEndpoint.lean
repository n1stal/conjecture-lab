import RecoveredPlaneData
open Real Set
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
namespace FranklRecovery.Features
open FranklEntropy Scalar

theorem interval_chain_cover (n:ℕ)(a b:Fin (n+1)→ℝ)
    (adj:∀k:Fin n,b k.castSucc=a k.succ)(x:ℝ)
    (hL:a 0≤x)(hU:x≤b (Fin.last n)):
    ∃i:Fin (n+1),a i≤x ∧ x≤b i:=by
  induction n with
  | zero=>exact ⟨0,hL,hU⟩
  | succ n ih=>
    by_cases h:x≤b (Fin.last n).castSucc
    · let A:Fin (n+1)→ℝ:=fun i=>a i.castSucc
      let B:Fin (n+1)→ℝ:=fun i=>b i.castSucc
      have hadj(k:Fin n):B k.castSucc=A k.succ:=by
        have E:=adj k.castSucc
        exact E
      obtain ⟨i,L,U⟩:=ih A B hadj hL h
      exact ⟨i.castSucc,L,U⟩
    · refine ⟨Fin.last (n+1),?_,hU⟩
      have E:=adj (Fin.last n)
      have E':b (Fin.last n).castSucc=a (Fin.last (n+1)):=E
      exact E' ▸ (lt_of_not_ge h).le

theorem Q_rational_bounds : 0≤Qlo ∧ Qlo≤Q ∧ Q≤Qhi:=by
  constructor
  · norm_num [Qlo]
  · have H:=FranklMaxCert.log_two_20digits
    unfold Qlo Qhi Q q
    constructor <;> nlinarith only [H.1,H.2]

def endpointFloor (j:Fin 24):ℝ:=(endpointLowers j:ℝ)/(dotScale:ℝ)-1/1000000

theorem endpointFloor_total : (544/100000:ℝ)-1/1000000<
    (∑j:Fin 24,endpointFloor j)/24:=by
  unfold endpointFloor
  simp_rw [Finset.sum_sub_distrib,div_eq_mul_inv,←Finset.sum_mul]
  have H:=coreMarginInt
  rw [List.sum_ofFn] at H
  have R:((24:ℤ)*5440000000000:ℝ)<(∑j:Fin 24,(endpointLowers j:ℝ)):=by exact_mod_cast H
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [dotScale,coefficientScale,featureScale] at *
  linarith only [R]

/-- All actual finite core profiles, from the continuum scalar witness.
No LP search enters this theorem and no sampling assumption occurs. -/
theorem all_core_endpoint_of_scalar
    (hScalar:∀(j:Fin 24)(k:Fin 23)(y:ℝ),0≤y→y≤1→
      (rowLowersData j k:ℝ)/(dotScale:ℝ)≤
        ∑i,(planesData j k).toReal.coeff (epData j).toReal i*features y i)
    (hD:∀y,0≤y→y≤1→DX y=ph y*(Q*ph y-d y))
    (hd0:∀y,0≤y→y≤1→0≤d y)(hd1:∀y,0≤y→y≤1→d y≤Q*ph y)
    (hBroad:∀y,0≤y→y≤1→binEntropy y≤4/5*ph y+27/400)
    {A:Type}[Fintype A](R:Law A)(x:A→ℝ)(hx0:∀a,0≤x a)(hx1:∀a,x a≤1)
    (hs:|(actualProfile R x).s-s0|≤eps)(he:z0≤(actualProfile R x).e)(j:Fin 24):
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
  have pl:=plane_sound P c X ⟨hr0,hr1⟩ hlw ha hb he e1 e0 hkap hlo hhi
    ⟨Q_rational_bounds.1,Q_rational_bounds.2.1⟩ Q_rational_bounds.2.2 hDb hs hmean
  have hW:=weighted_plane_from_scalar P c R x ((rowLowersData j k:ℝ)/(dotScale:ℝ)) hx0 hx1 (hScalar j k)
  have H: (endpointLowers j:ℝ)/(dotScale:ℝ)≤(rowLowersData j k:ℝ)/(dotScale:ℝ):=
    div_le_div_of_nonneg_right (by exact_mod_cast lowChecks j k) (by norm_num [dotScale,coefficientScale,featureScale])
  unfold endpointFloor
  nlinarith only [H,hW,pl]

#print axioms endpointFloor_total
#print axioms all_core_endpoint_of_scalar
end FranklRecovery.Features
