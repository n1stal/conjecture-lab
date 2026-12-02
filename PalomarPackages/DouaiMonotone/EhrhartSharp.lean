module
public import GeometricSharp
public import AnalyticRidgeSum

@[expose] public section

open Matrix MeasureTheory Set Finset Filter DouaiStellar DouaiBarycentric Polynomial
open scoped Topology Pointwise
namespace DouaiSharp
/-- The actual, dimension-independent strict lower bound on the variance
of the Ehrhart h-star numerator. The polynomial is characterized by the
ordinary lattice counts of all dilates. No fan, curvature, or derivative
is assumed, and both ordered ridge sums are eliminated. -/
theorem ehrhart_variance_excess_irredundant {k:ℕ} (P:ReflexiveHV (Dim k)) (H:ℤ[X])
    (hH:IsEhrhartNumerator P H) (hstrict:∀u∈P.normals,FacetStrict P u):
    0<(hMass H:ℝ) ∧ sharpConstant<(centeredSecondMoment H (k+2):ℝ)/(hMass H:ℝ)-(k+2:ℝ)/12:=by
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
  let raw:=hv_sharp_measured_ridges (reindexed P) A (by rfl) rfl (reindexed_facetStrict P hstrict)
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
  have bound:sharpConstant<R/m/12:=by rw [←conv];exact raw
  have M:(centeredSecondMoment H (k+2):ℝ)=(k+2:ℝ)*m/12+R/12:=moment
  refine ⟨mp,?_⟩
  change sharpConstant < (centeredSecondMoment H (k+2):ℝ)/m-(k+2:ℝ)/12
  rw [M];convert bound using 1;field_simp;ring
end DouaiSharp
#print axioms DouaiSharp.ehrhart_variance_excess_irredundant
