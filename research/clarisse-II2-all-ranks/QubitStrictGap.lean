module
public import ContactNecessity

@[expose] public section
open Matrix Finset Filter Complex
open scoped Topology ComplexOrder ComplexConjugate BigOperators Matrix.Norms.Elementwise
namespace QubitCollar
open PPTBoundary
noncomputable section
variable {m n:ℕ}
local notation "M" => Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ
private theorem hs_entry_le {K:Type*} [Fintype K] {X:Matrix K K ℂ} (hh:X.IsHermitian) (i j:K) :
    ‖X i j‖^2≤purity X := by
  have he:=hsNormSq_sum X
  rw [hh.eq] at he
  rw [purity,he]
  exact (single_le_sum (s:=univ) (fun k _=>sq_nonneg ‖X i k‖) (mem_univ j)).trans
    (single_le_sum (s:=univ) (fun k _=>sum_nonneg (fun l _=>sq_nonneg ‖X k l‖)) (mem_univ i))

/-- Contact necessity plus exclusion of *actual* product complements suffices for
a uniform strictly positive purity gap, not merely pointwise nonattainment. -/
theorem uniform_gap_of_product_holes_excluded [Nonempty (Fin m×Fin n)] (hd:1<((m*n:ℕ):ℝ))
    (hex:∀q:Fin m×Fin n→ℂ, linf q q=1 → isProduct q →
      ((((m*n:ℕ):ℝ)-1)⁻¹ • rayHole q)∉closure {X:M|PPTEntangled X}) :
    ∃δ:ℝ,0<δ ∧ ∀X:M,PPTEntangled X → (((m*n:ℕ):ℝ)-1)⁻¹+δ≤purity X := by
  let r:ℝ:=(((m*n:ℕ):ℝ)-1)⁻¹
  have hr:0≤r:=inv_nonneg.mpr (sub_nonneg.mpr hd.le)
  let S:Set M:={X|PPTEntangled X ∧ purity X≤r+1}
  have hs:S⊆Metric.closedBall (0:M) (r+2):=by
    intro X hX
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖(fun i=>fun j=>X i j)‖≤r+2
    rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro j
    have ha:‖X i j‖^2≤r+1:=(hs_entry_le hX.1.2.1.isHermitian i j).trans hX.2
    nlinarith [sq_nonneg (‖X i j‖-1),norm_nonneg (X i j)]
  have hc:IsCompact (closure S):=(isCompact_closedBall (0:M) (r+2)).of_isClosed_subset
    isClosed_closure (closure_minimal hs Metric.isClosed_closedBall)
  by_cases he:S.Nonempty
  · obtain ⟨X0,hx0,hmin⟩:=hc.exists_isMinOn he.closure purity_continuous_matrix.continuousOn
    have hE:closure S⊆closure {X:M|PPTEntangled X}:=closure_mono (fun _ h=>h.1)
    have hlow:closure S⊆{X:M | r≤purity X}:=closure_minimal
      (fun _ h=>(purity_gt_classical_ball hd h.1).le) (isClosed_le continuous_const purity_continuous_matrix)
    have hne:r≠purity X0:=by
      intro hf
      obtain ⟨q,hq,hqp,eq⟩:=contact_necessity hd (hE hx0) hf.symm
      exact hex q hq hqp (eq ▸ hE hx0)
    have hlt:r<purity X0:=lt_of_le_of_ne (hlow hx0) hne
    refine ⟨min (purity X0-r) 1,lt_min (sub_pos.mpr hlt) zero_lt_one,?_⟩
    intro X hX
    by_cases hxp:purity X≤r+1
    · have hmin':purity X0≤purity X:=hmin (subset_closure (show X∈S from ⟨hX,hxp⟩))
      have :=min_le_left (purity X0-r) (1:ℝ)
      change r+_≤_
      linarith
    · have :=min_le_right (purity X0-r) (1:ℝ)
      change r+_≤_
      linarith
  · refine ⟨1,zero_lt_one,?_⟩
    intro X hX
    change r+1≤purity X
    exact le_of_not_ge (fun h=>he ⟨X,hX,h⟩)
#print axioms uniform_gap_of_product_holes_excluded
end
end QubitCollar
