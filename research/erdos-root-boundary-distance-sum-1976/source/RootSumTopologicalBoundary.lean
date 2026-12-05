module
public import RootSumFinal
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Normed.Module.RCLike.Real

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Metric Set Polynomial Finset
open scoped BigOperators

/-- The exact topological frontier of the open lemniscate equals the
modulus level, including at critical points of the polynomial. -/
theorem modulusLevel_eq_frontier {P : ℂ[X]} (hp : 0 < P.natDegree)
    {t : ℝ} (ht : 0 < t) :
    modulusLevel P t = frontier {z : ℂ | ‖P.eval z‖ < t} := by
  have ho := P.isOpenQuotientMap_eval hp.ne'
  have he := ho.isOpenMap.preimage_frontier_eq_frontier_preimage
    ho.continuous (Metric.ball (0 : ℂ) t)
  rw [frontier_ball (0 : ℂ) ht.ne'] at he
  convert he using 1
  · ext z
    simp [modulusLevel,Metric.mem_sphere,dist_eq_norm]
  · congr 1
    ext z
    simp [Metric.mem_ball,dist_eq_norm]

/-- The closed lemniscate has precisely the same topological frontier. -/
theorem modulusLevel_eq_closed_frontier {P : ℂ[X]} (hp : 0 < P.natDegree)
    {t : ℝ} (ht : 0 < t) :
    modulusLevel P t = frontier {z : ℂ | ‖P.eval z‖ ≤ t} := by
  have ho := P.isOpenQuotientMap_eval hp.ne'
  have he := ho.isOpenMap.preimage_frontier_eq_frontier_preimage
    ho.continuous (Metric.closedBall (0 : ℂ) t)
  rw [frontier_closedBall (0 : ℂ) ht.ne'] at he
  convert he using 1
  · ext z
    simp [modulusLevel,Metric.mem_sphere,dist_eq_norm]
  · congr 1
    ext z
    simp [Metric.mem_closedBall,dist_eq_norm]

/-- The distance occurring in the exact inequality is the distance to the
literal topological boundary, not a geometric proxy. -/
theorem rootLevelDistance_eq_boundary {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℂ) {t : ℝ} (ht : 0 < t) (i : Fin n) :
    rootLevelDistance a t i =
      Metric.infDist (a i) (frontier {z : ℂ | ‖(rootPolynomial a).eval z‖ < t}) := by
  unfold rootLevelDistance
  rw [modulusLevel_eq_frontier (by simpa using hn) ht]

theorem root_topological_boundary_sum_lower {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℂ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (ha : ∀ i, ‖a i‖ ≤ 1) :
    (n : ℝ) * ((1+t)^(1/(n:ℝ))-1) ≤
      ∑ i, Metric.infDist (a i) (frontier {z : ℂ | ‖(rootPolynomial a).eval z‖ < t}) := by
  simp_rw [← rootLevelDistance_eq_boundary hn a ht]
  exact root_boundary_sum_lower hn a ht ht1 ha

#print axioms modulusLevel_eq_frontier
#print axioms modulusLevel_eq_closed_frontier
#print axioms rootLevelDistance_eq_boundary
#print axioms root_topological_boundary_sum_lower
#print axioms root_boundary_sum_lower
#print axioms root_boundary_sum_attained
#print axioms root_boundary_sum_eq_iff
#print axioms root_boundary_sum_degree_one
#print axioms root_boundary_sum_gt_log_two
#print axioms root_boundary_sum_log_two_sharp
end Erdos1976RootSum
