module
public import Averaged
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SongChen
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {α : Type*} [Fintype α] [DecidableEq α]

def outer (u : α → ℂ) : Matrix α α ℂ := vecMulVec u (star u)

theorem outer_apply (u : α → ℂ) (i j : α) : outer u i j = u i * conj (u j) := rfl

theorem trace_outer (u : α → ℂ) : (trace (outer u)).re = norm2 u := by
  simp [trace, diag_apply, outer_apply, norm2, Complex.mul_conj]

theorem norm2_nonneg (u : α → ℂ) : 0 ≤ norm2 u := sum_nonneg (fun _i _ => Complex.normSq_nonneg _)

theorem psd_rankone_of_eq (A : Matrix α α ℂ) (hA : A.PosSemidef)
    (heq : (trace (A*A)).re = ((trace A).re)^2) : ∃ u : α → ℂ, A = outer u := by
  let f := hA.1.eigenvalues
  have hf : ∀ i, 0 ≤ f i := hA.eigenvalues_nonneg
  have hsum : (∑ i, f i ^ 2) = (∑ i, f i)^2 := by
    rw [psd_trace_sq_formula A hA, hA.1.trace_eq_sum_eigenvalues] at heq
    simpa [f] using heq
  let g (i j : α) : ℝ := if i = j then 0 else f i * f j
  have hg : ∀ i j, 0 ≤ g i j := by
    intro i j; unfold g; split_ifs
    · exact le_rfl
    · exact mul_nonneg (hf i) (hf j)
  have hstep (i : α) : (∑ j, g i j) = f i * (∑ j, f j) - f i^2 := by
    have hi (j : α) : g i j = f i * f j - (if i=j then f i^2 else 0) := by
      unfold g; split_ifs with h <;> simp [h, pow_two]
    simp only [hi, sum_sub_distrib, ← Finset.mul_sum]
    simp [eq_comm]
  have hzero : (∑ i, ∑ j, g i j) = 0 := by
    simp only [hstep, sum_sub_distrib, ← Finset.sum_mul]
    rw [← pow_two, ← hsum, sub_self]
  have hpair : ∀ i j, i ≠ j → f i * f j = 0 := by
    intro i j hne
    have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => hg i j))).mp hzero i (mem_univ _)
    have hj := (sum_eq_zero_iff_of_nonneg (fun j _ => hg i j)).mp hz j (mem_univ _)
    simpa [g,hne] using hj
  by_cases h : ∃ k, 0 < f k
  · obtain ⟨k,hk⟩ := h
    have hzero_other : ∀ i, i ≠ k → f i = 0 := by
      intro i hi
      exact (mul_eq_zero.mp (hpair i k hi)).resolve_right (ne_of_gt hk)
    let U : Matrix α α ℂ := hA.1.eigenvectorUnitary
    let u : α → ℂ := fun i => (Real.sqrt (f k) : ℂ) * U i k
    refine ⟨u, ?_⟩
    have hdiag : diagonal (RCLike.ofReal ∘ f : α → ℂ) = diagonal (Pi.single k (f k : ℂ)) := by
      apply congrArg diagonal
      funext i
      by_cases hi : i=k
      · subst i; simp
      · simp [Pi.single_apply,hi,hzero_other i hi]
    calc
      A = U * diagonal (RCLike.ofReal ∘ f) * Uᴴ := by
        have hs := hA.1.spectral_theorem
        change A = U * diagonal (RCLike.ofReal ∘ f) * Uᴴ at hs
        exact hs
      _ = outer u := by
        rw [hdiag]
        have hmul (i j : α) : (U * diagonal (Pi.single k (f k : ℂ))) i j = U i j * (Pi.single k (f k : ℂ) : α → ℂ) j := by
          simp [Matrix.mul_apply, diagonal_apply]
        ext i j
        rw [Matrix.mul_apply]
        simp only [hmul, Matrix.conjTranspose_apply, Pi.single_apply, outer_apply, u, star_mul, Complex.conj_ofReal]
        simp only [mul_ite, ite_mul, mul_zero, zero_mul]
        simp
        have hs : (Real.sqrt (f k) : ℂ) * (Real.sqrt (f k) : ℂ) = (f k : ℂ) := by
          norm_cast
          exact Real.mul_self_sqrt (hf k)
        calc
          _ = (Real.sqrt (f k) : ℂ) * (Real.sqrt (f k) : ℂ) * (U i k * conj (U j k)) := by rw [hs]; ring
          _ = _ := by ring
  · have hz (i : α) : f i=0 := le_antisymm (le_of_not_gt (fun hi => h ⟨i,hi⟩)) (hf i)
    refine ⟨0,?_⟩
    have hd : diagonal (RCLike.ofReal ∘ f : α → ℂ) = 0 := by
      ext i j
      by_cases h : i=j <;> simp [diagonal_apply,h,hz]
    have hs := hA.1.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at hs
    rw [← show f = hA.1.eigenvalues from rfl, hd, mul_zero, zero_mul] at hs
    simp [hs, outer]

end
end SongChen
