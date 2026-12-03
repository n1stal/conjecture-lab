import ExactContact
open Matrix Finset Complex Filter
open scoped Topology ComplexOrder ComplexConjugate BigOperators Matrix.Norms.Elementwise
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {m n:ℕ}
local notation "M" => Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ

theorem closure_PPT_trace_Hermitian {X:M} (hc:X∈closure {X:M | PPTEntangled X}) :
    X.IsHermitian ∧ X.trace=1 := by
  let : FirstCountableTopology M := inferInstanceAs (FirstCountableTopology ((Fin m×Fin n)→(Fin m×Fin n)→ℂ))
  obtain ⟨T,h,ht⟩:=mem_closure_iff_seq_limit.mp hc
  have c:Continuous (fun A:M=>A.trace) := by simp only [trace,Matrix.diag];fun_prop
  exact ⟨Matrix.isClosed_setOfPred_isHermitian.mem_of_tendsto ht
    (Eventually.of_forall (fun i=>(h i).2.1.isHermitian)),
    tendsto_nhds_unique ((c.tendsto X).comp ht) (by
      simpa only [Function.comp_def,fun i=>(h i).1] using (tendsto_const_nhds (f:=atTop) (x:=(1:ℂ))))⟩

theorem closure_PPT_distance_at_bound_iff [Nonempty (Fin m×Fin n)] {X:M}
    (hd:1<((m*n:ℕ):ℝ)) (hc:X∈closure {X:M | PPTEntangled X}) :
    distToMixed X=Real.sqrt ((((m*n:ℕ):ℝ)*(((m*n:ℕ):ℝ)-1))⁻¹) ↔
      purity X=(((m*n:ℕ):ℝ)-1)⁻¹ := by
  obtain ⟨hH,htr⟩:=closure_PPT_trace_Hermitian hc
  let d:ℝ:=(m*n:ℕ)
  have hn : 0<d := by dsimp [d];linarith
  have hdj:0<d-1 := sub_pos.mpr hd
  have h0:0≤hsDistSq X (mixed (Fin m×Fin n)) := by
    simp only [hsDistSq,hsNormSq_sum];exact sum_nonneg (fun i _=>sum_nonneg (fun j _=>sq_nonneg _))
  have h1:0≤(d*(d-1))⁻¹ := by positivity
  have expr : (d*(d-1))⁻¹=(d-1)⁻¹-d⁻¹ := by field_simp [hn.ne',hdj.ne'];ring
  have eq:=hsDistSq_mixed hH htr
  change hsDistSq X (mixed (Fin m×Fin n))=purity X-(Fintype.card (Fin m×Fin n):ℝ)⁻¹ at eq
  have card:(Fintype.card (Fin m×Fin n):ℝ)=d:=by simp [d]
  rw [card] at eq
  change Real.sqrt (hsDistSq X (mixed (Fin m×Fin n)))=Real.sqrt ((d*(d-1))⁻¹) ↔ purity X=(d-1)⁻¹
  rw [Real.sqrt_inj h0 h1,eq,expr]
  exact sub_left_inj

/-- The closest points in the closure of PPT-entangled states in the ordinary
Hilbert–Schmidt metric, expressed literally as complements of normalized
complex product rays. Both the metric and the positivity notions are physical. -/
theorem closest_ordinary_PPT_entangled_HS_locus (hm:3≤m) (hn:3≤n) (X:M) :
    (X∈closure {Y:M|PPTEntangled Y} ∧
      distToMixed X=Real.sqrt ((((m*n:ℕ):ℝ)*(((m*n:ℕ):ℝ)-1))⁻¹)) ↔
    ∃(x:Fin m→ℂ) (y:Fin n→ℂ), (∑p:Fin m×Fin n,normSq (x p.1*y p.2))=1 ∧
       X=(((m*n:ℕ):ℝ)-1)⁻¹ • (1-dyad (prodVec x y) (prodVec x y)) := by
  let : Nonempty (Fin m×Fin n):=⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
  have hd:1<((m*n:ℕ):ℝ):=by exact_mod_cast (show 1<m*n by nlinarith)
  rw [←PPT_entangled_GurvitsBarnum_contact_exact hm hn X]
  by_cases hc:X∈closure {Y:M|PPTEntangled Y}
  · rw [and_iff_right hc,and_iff_right hc]; exact closure_PPT_distance_at_bound_iff hd hc
  · simp [hc]

#print axioms closest_ordinary_PPT_entangled_HS_locus
end
end PPTBoundary
