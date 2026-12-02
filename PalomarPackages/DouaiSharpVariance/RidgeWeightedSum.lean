module
public import WallDouble

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

/-- Exact real ridge-weight identity used in the variance computation:
ordered adjacent-pair sum equals twice the wall-bending sum. -/
theorem sum_bend_eq_ridges (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    (hstrict:∀ u∈P.normals,FacetStrict P u) :
    (∑ p∈adjacentPairs P,(dualLength p.1 p.2:ℝ)*ridgeNormVolume P p.1 p.2)=
    2*∑ w:↥(walls F), (bend P F w.val (wallNeighbor F w):ℝ)*wallWeight P w.val := by
  have he:∑ p∈adjacentPairs P,(dualLength p.1 p.2:ℝ)*ridgeNormVolume P p.1 p.2=
    ∑ p∈adjacentPairs P,∑ w:↥(walls F),
      if w.val∈fullShared P F p.1 p.2 then (dualLength p.1 p.2:ℝ)*wallWeight P w.val else 0 := by
    apply sum_congr rfl
    intro p hp
    rw [ridgeNormVolume_glue P F hray hprof hstrict hp]
    change (dualLength p.1 p.2:ℝ)*(∑ w∈fullShared P F p.1 p.2,wallWeight P w)=_
    rw [fullShared_sum_walls P F,mul_sum]
    apply sum_congr rfl
    intro w _
    split<;>simp
  rw [he,sum_comm,mul_sum]
  apply sum_congr rfl
  intro w _
  have he':∑ p∈adjacentPairs P,(if w.val∈fullShared P F p.1 p.2 then (dualLength p.1 p.2:ℝ)*wallWeight P w.val else 0)=
    (∑ p∈adjacentPairs P,if w.val∈fullShared P F p.1 p.2 then (dualLength p.1 p.2:ℝ) else 0)*wallWeight P w.val := by
    rw [sum_mul]
    apply sum_congr rfl
    intro p _
    split<;>simp
  rw [he',wall_double_fiber P F hray hprof hstrict w]
  ring

#print axioms sum_bend_eq_ridges
end DouaiBarycentric


