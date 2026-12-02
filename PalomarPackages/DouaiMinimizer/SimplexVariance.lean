module
public import DouaiAllDimensions
public import SimplexRankOne

@[expose] public section

open Matrix MeasureTheory Set Finset Filter DouaiStellar DouaiStar DouaiBarycentric Polynomial
open scoped Topology Pointwise
namespace DouaiSharp
/-- Exact h-star variance excess of an irredundantly presented reflexive
polytope, expressed by its normalized mixed support derivatives. -/
theorem exact_ridge_excess {k:ℕ} (P:ReflexiveHV (Dim k))
    (hstrict:∀u∈P.normals,FacetStrict P u):
    varianceExcess P=(∑i∈(reindexed P).normals,∑j∈(reindexed P).normals,
      if i=j then 0 else ridgeMatrix (reindexed P).normals i j*(latticeLength i j:ℝ)^2)/12:=by
  let H:=ehrhartStar P
  have hH:=ehrhartStar_spec P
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
  rw [conv]
  unfold varianceExcess
  change (centeredSecondMoment H (Fintype.card (Dim k)):ℝ)/m-(Fintype.card (Dim k):ℝ)/12=R/m/12
  simp only [Dim,Coord,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,Nat.cast_add,Nat.cast_ofNat]
  rw [M];field_simp;ring

theorem simplex_excess {k:ℕ} (P:ReflexiveHV (Dim k)) (hstrict:∀u∈P.normals,FacetStrict P u)
    (b:(Fin (k+2)→ℤ)→ℝ) (law:SimplexSupportLaw (reindexed P).normals b):
    varianceExcess P=(∑i∈(reindexed P).normals,∑j∈(reindexed P).normals,
      if i=j then 0 else b i*b j*(latticeLength i j:ℝ)^2)/12:=by
  classical
  rw [exact_ridge_excess P hstrict]
  congr 1;apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj
  by_cases ij:i=j
  · simp [ij]
  · simp [ij,simplex_matrix_offdiag _ b (hv_compact _) law hi hj ij]
end DouaiSharp
#print axioms DouaiSharp.simplex_excess
