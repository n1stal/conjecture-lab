module
public import MonotoneIntegral
public import MonotoneGeometry
@[expose] public section
open Matrix MeasureTheory Set Finset Filter DouaiStellar DouaiStar DouaiBarycentric Polynomial
namespace DouaiSharp
theorem next_simplex_irredundant {k:ℕ} (P:ReflexiveHV (Dim k)) (H:ℤ[X])
    (hH:IsEhrhartNumerator P H) (hstrict:∀u∈P.normals,FacetStrict P u):
    1-cut (k+2) ≤12*((centeredSecondMoment H (k+2):ℝ)/(hMass H:ℝ)-(k+2:ℝ)/12):=by
  classical
  let A:=(reindexed P).normals
  let m:ℝ:=hMass H
  let R:=∑p∈adjacentPairs P,(dualLength p.1 p.2:ℝ)*ridgeNormVolume P p.1 p.2
  obtain ⟨mass,moment⟩:=ehrhart_weighted_variance_identity P hH hstrict
  have V:HVolume A (fun _=>1)=(volume (bodyFin P)).toReal:=by
    change (volume (bodyOn (reindexed P).normals)).toReal=_;rw [reindexed_body]
  have vp:=volume_base_pos A (hv_compact (reindexed P))
  have mass':m=((k+2).factorial:ℝ)*HVolume A (fun _=>1):=by rw [V];exact mass
  have mp:0<m:=by rw [mass'];positivity
  have scaler:(k.factorial:ℝ)*ridgeScale A=m:=by
    rw [mass',Nat.factorial_succ,Nat.factorial_succ]
    unfold ridgeScale areaScale;push_cast;ring
  have mpos:0<(k.factorial:ℝ):=by positivity
  have rp:0<ridgeScale A:=(scale_pos A (hv_compact (reindexed P))).2
  have conv:(∑i∈A,∑j∈A,if i=j then 0 else ridgeMatrix A i j*(latticeLength i j:ℝ)^2)=R/m:=by
    calc
      _ = (∑i∈A,∑j∈A,if i=j then 0 else secEntry A i j (fun _=>1)*(latticeLength i j:ℝ)^2)/ridgeScale A:=by
        rw [sum_div];apply sum_congr rfl;intro i _
        rw [sum_div];apply sum_congr rfl;intro j _
        by_cases ij:i=j
        · simp [ij]
        · simp [ij,Ne.symm ij,ridgeMatrix,hessianEntry];ring
      _ = (R/(k.factorial:ℝ))/ridgeScale A:=by rw [analytic_weighted_ridge_sum P hstrict]
      _ = R/m:=by rw [←scaler];field_simp
  have M:(centeredSecondMoment H (k+2):ℝ)=(k+2:ℝ)*m/12+R/12:=moment
  have E:12*((centeredSecondMoment H (k+2):ℝ)/m-(k+2:ℝ)/12)=R/m:=by
    rw [M];field_simp;ring
  obtain ⟨W,B,C,hw,hv,mpos,repr⟩:=integral_data P H hH
  have mz:(massZ H:ℝ)=m:=by dsimp only [m];rw [←massZ_eq];norm_cast
  by_contra! hbad
  have bv:=small_ridge_volume (reindexed P) A (by rfl) rfl (reindexed_facetStrict P hstrict) (by rw [conv,←E];exact hbad)
  have old:=((ehrhart_variance_excess P H hH).2)
  have fr:=farey_forces (by omega:2≤k+2) W (massZ H) B C hw hv mpos (by rw [mz,mass'];exact bv) (by rw [repr];linarith)
  rw [repr] at fr
  linarith
theorem next_simplex_lower {k:ℕ}(P:ReflexiveHV (Dim k)):
    varianceExcess (sylvesterPoly (k+1))≤varianceExcess P:=by
  let H:=ehrhartStar P
  obtain ⟨Q,_,_,body,strict⟩:=exists_irredundant P
  have hh:=next_simplex_irredundant Q H (sameBody_ehrhart P Q body.symm (ehrhartStar_spec P)) strict
  have e:varianceExcess (sylvesterPoly (k+1))=(1-cut (k+2))/12:=by
    rw [sylvesterPoly_excess];unfold cut pref;ring
  rw [e];unfold varianceExcess
  change _≤(centeredSecondMoment H _:ℝ)/_ - _
  simp [Dim,Coord,Fintype.card_sum];linarith
theorem dim_antitone : Antitone (fun k=>sInf (dimensionalValues k)) :=by
  apply antitone_nat_of_succ_le
  intro k
  apply (dim_upper (k+1)).trans
  apply le_csInf ⟨_,sylvester_mem_dimensional k⟩
  rintro r ⟨P,rfl⟩;exact next_simplex_lower P
/-- Fixed-dimensional least excess, indexed by positive dimension m+1, in the standard lattice. -/
def dimensionValues (m:ℕ):Set ℝ:={r|∃P:ReflexiveHV (Fin (m+1)),r=varianceExcess P}
theorem dimension_succ_values(k:ℕ):dimensionValues (k+1)=dimensionalValues k:=by
  ext r;constructor
  · rintro ⟨P,rfl⟩
    exact ⟨transportPoly (dimEquiv k) P,(transport_excess (dimEquiv k) P).symm⟩
  · rintro ⟨P,rfl⟩
    exact ⟨transportPoly (dimEquiv k).symm P,(transport_excess (dimEquiv k).symm P).symm⟩
theorem dimension_zero_values:dimensionValues 0={(1:ℝ)/6}:=by
  ext r;constructor
  · rintro ⟨P,rfl⟩;exact excess_dim_one P
  · intro h
    change r=1/6 at h;subst r
    let S:InterceptData (Fin 1):=⟨fun _=>2,2,by decide,by decide,by decide,by decide⟩
    exact ⟨S.poly,(excess_dim_one S.poly).symm⟩
/-- Every larger dimension has least excess no greater than the preceding dimension. -/
theorem douai_monotone : Antitone (fun m=>sInf (dimensionValues m)):=by
  apply antitone_nat_of_succ_le
  intro m;cases m with
  | zero=>
    rw [dimension_succ_values,dimension_zero_values,csInf_singleton]
    apply (dim_upper 0).trans
    rw [sylvesterPoly_excess];norm_num [sum_range_succ,term,den]
  | succ k=>
    rw [dimension_succ_values (k+1),dimension_succ_values k]
    exact dim_antitone (Nat.le_succ k)
end DouaiSharp
#print axioms DouaiSharp.next_simplex_lower
#print axioms DouaiSharp.douai_monotone
