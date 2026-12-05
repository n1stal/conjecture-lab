module
public import IntervalRoots
public import IntervalAmplification

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace GhRaInterval2026
open Polynomial Finset
open scoped BigOperators Classical

theorem endpoint_away_identity {n k:ℕ} (hn:0<n) {z:ℂ}
    (haway:∀i∈movedIndices n k,0<‖z+2-(offset i:ℂ)‖) :
    ‖(endpointPolynomial n k).eval z‖ =
      ‖(intervalQ n).eval z‖*correction n k z := by
  rw [endpointPolynomial,rootPolynomial_norm,intervalQ_eq_rootPolynomial hn,
      rootPolynomial_norm]
  unfold correction movedIndices
  rw [Finset.prod_filter,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hbase:z-baseRoot i=z+2-(offset i:ℂ):=by
    unfold baseRoot
    push_cast
    ring
  by_cases h:i.val<k
  · have hmem:i∈movedIndices n k:=by simp [movedIndices,h]
    have hden:(‖z+2-(offset i:ℂ)‖:ℝ)≠0:=(haway i hmem).ne'
    simp only [movedRoot,if_pos h,hbase,sub_neg_eq_add]
    field_simp [hden] <;> ring
  · simp only [movedRoot,if_neg h,mul_one]

theorem endpoint_norm_outside {n k:ℕ} {z:ℂ}
    (hz:z∈unitSet (endpointPolynomial n k)) : ‖z‖<3 := by
  have hh:=unitSet_rootPolynomial_subset (@movedRoot_interval n k) hz
  simpa [Metric.mem_ball,dist_zero_right] using hh

theorem endpoint_monic (n k:ℕ) : (endpointPolynomial n k).Monic :=
  rootPolynomial_monic _

theorem endpoint_degree (n k:ℕ) : (endpointPolynomial n k).natDegree=n :=
  rootPolynomial_degree _

theorem endpoint_actual_roots {n k:ℕ} {z:ℂ}
    (hz:(endpointPolynomial n k).IsRoot z) : intervalRoot z := by
  obtain ⟨i,hi⟩:=rootPolynomial_roots (@movedRoot n k) hz
  rw [hi]
  exact movedRoot_interval i

end GhRaInterval2026
