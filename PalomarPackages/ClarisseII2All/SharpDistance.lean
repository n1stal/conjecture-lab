module
public import StrongContact

@[expose] public section
open Matrix Filter
open scoped Topology BigOperators ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PPTBoundary
noncomputable section

/-- Squared physical Hilbert–Schmidt distance, with conjugate transpose. -/
def hsDistSq {K : Type*} [Fintype K] (X Y : Matrix K K ℂ) : ℝ :=
  ((X-Y)ᴴ * (X-Y)).trace.re

/-- The maximally mixed density in dimension |K|. -/
def mixed (K : Type*) [Fintype K] [DecidableEq K] : Matrix K K ℂ :=
  (Fintype.card K:ℝ)⁻¹ • 1

theorem hsDistSq_mixed {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {X : Matrix K K ℂ} (hh : X.IsHermitian) (ht : X.trace=1) :
    hsDistSq X (mixed K) = purity X - (Fintype.card K:ℝ)⁻¹ := by
  let d : ℝ := (Fintype.card K:ℝ)
  have hd : d ≠ 0 := by dsimp [d]; exact_mod_cast Fintype.card_ne_zero
  have hy : (mixed K).IsHermitian := by
    unfold mixed Matrix.IsHermitian; simp
  rw [hsDistSq, (hh.sub hy).eq,sub_mul,mul_sub,mul_sub,
    trace_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re]
  simp only [mixed,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,trace_smul,
    Matrix.trace_one,ht,Complex.smul_re,Complex.one_re]
  change purity X - d⁻¹*1 - (d⁻¹*1 - d⁻¹*(d⁻¹*d)) = _
  rw [inv_mul_cancel₀ hd]
  ring

/-- Physical Euclidean/Frobenius radius approach by full-rank PPT entangled states,
also having full-rank partial transpose, in *every* pair of local dimensions ≥3.
The inverse squared-radius denominator is D(D−1), D=m*n. -/
theorem fullrank_PPT_entangled_HS_distance_tends_to_GurvitsBarnum {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ ρ : ℝ → Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      (∀ t, 0 < t → 2*t ≤ 1 → (ρ t).trace = 1 ∧ (ρ t).PosDef ∧
        (HildebrandPhysical.pt (ρ t)).PosDef ∧ ¬ Separable (ρ t)) ∧
      Tendsto (fun t => hsDistSq (ρ t) (mixed (Fin m×Fin n))) (𝓝[>] (0:ℝ))
        (𝓝 ((((m*n:ℕ):ℝ)*(((m*n:ℕ):ℝ)-1))⁻¹)) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ρ,hρ,hlim⟩ := fullrank_PPT_entangled_purities_tend_to_GurvitsBarnum hm hn
  refine ⟨ρ,hρ,?_⟩
  let d : ℝ := ((m*n:ℕ):ℝ)
  have hd : 1 < d := by
    have hp : 9 ≤ m*n := Nat.mul_le_mul hm hn
    dsimp [d]; exact_mod_cast (show 1 < m*n by omega)
  have hval : (d-1)⁻¹ - d⁻¹ = (d*(d-1))⁻¹ := by
    field_simp [show 0<d by linarith,show 0<d-1 by linarith]; ring
  have hlim' : Tendsto (fun t => purity (ρ t)-d⁻¹) (𝓝[>] (0:ℝ)) (𝓝 ((d-1)⁻¹-d⁻¹)) :=
    hlim.sub tendsto_const_nhds
  rw [← hval]
  apply hlim'.congr'
  filter_upwards [self_mem_nhdsWithin,(show Set.Iio (1/2:ℝ) ∈ 𝓝[>] (0:ℝ) from
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))] with t ht hsmall
  have ht' : 0<t := ht
  have hsmall' : t<1/2 := hsmall
  obtain ⟨hx,hp,-,-⟩ := hρ t ht' (by linarith)
  simpa [Fintype.card_prod,Fintype.card_fin,d] using (hsDistSq_mixed hp.isHermitian hx).symm

#print axioms fullrank_PPT_entangled_HS_distance_tends_to_GurvitsBarnum
end
end PPTBoundary
