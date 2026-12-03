module
public import Moments
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SongChen
noncomputable section
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem correctedMean_sum {ι : Type*} [Fintype ι] (f : ι → (α → ℂ) → ℂ) :
    correctedMean (fun z => ∑ i, f i z) = ∑ i, correctedMean (f i) := by
  unfold correctedMean phaseMean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset (α → Fin 4))) (t := (univ : Finset ι)),
      Finset.sum_comm (s := (univ : Finset α)) (t := (univ : Finset ι))]

theorem correctedMean_const_mul (c : ℂ) (f : (α → ℂ) → ℂ) :
    correctedMean (fun z => c * f z) = c * correctedMean f := by
  unfold correctedMean phaseMean
  simp only [← Finset.mul_sum]
  ring

theorem correctedMean_sub (f g : (α → ℂ) → ℂ) :
    correctedMean (fun z => f z - g z) = correctedMean f - correctedMean g := by
  unfold correctedMean phaseMean
  simp only [Finset.sum_sub_distrib]
  ring

theorem correctedMean_re_nonneg (f : (α → ℂ) → ℂ) (h : ∀ z, 0 ≤ (f z).re) :
    0 ≤ (correctedMean f).re := by
  unfold correctedMean phaseMean
  simp only [Complex.add_re, Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg (fun θ _ => h _))) (sum_nonneg (fun i _ => h _))

theorem correctedMean_re_zero_basis (f : (α → ℂ) → ℂ) (h : ∀ z, 0 ≤ (f z).re)
    (hz : (correctedMean f).re = 0) (i : α) : (f (Pi.single i 1)).re = 0 := by
  have hphase : 0 ≤ (phaseMean f).re := by
    unfold phaseMean
    simp only [Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg (fun θ _ => h _))
  have hsum : 0 ≤ ∑ i : α, (f (Pi.single i 1)).re := sum_nonneg (fun i _ => h _)
  unfold correctedMean at hz
  simp only [Complex.add_re, Complex.re_sum] at hz
  have hzsum : (∑ i : α, (f (Pi.single i 1)).re) = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h _)).mp hzsum i (mem_univ _)


theorem correctedMean_quad_mul (A B : Matrix α α ℂ) :
    correctedMean (fun z => quad A z * quad B z) = trace A * trace B + trace (A * B) := by
  unfold quad
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp only [correctedMean_sum]
  have h (i j k l : α) : correctedMean (fun z => (conj (z i) * A i j * z j) *
      (conj (z k) * B k l * z l)) =
      A i j * B k l * ((if i = j ∧ k = l then 1 else 0) + (if i = l ∧ k = j then 1 else 0)) := by
    calc
      _ = correctedMean (fun z => (A i j * B k l) *
          (conj (z i) * z j * conj (z k) * z l)) := by congr 1; funext z; ring
      _ = _ := by rw [correctedMean_const_mul, fourthMoment]
  simp only [h, mul_add, sum_add_distrib]
  congr 1
  · simp [trace, Matrix.diag_apply, ite_and, mul_ite, Finset.mul_sum, Finset.sum_mul]
  · simp [trace, Matrix.diag_apply, Matrix.mul_apply, ite_and, mul_ite]
    rw [sum_comm]


def compress (H : Matrix (α × β) (α × β) ℂ) (z : α → ℂ) : Matrix β β ℂ :=
  fun a b => quad (fun i j => H (i,a) (j,b)) z

def ptLeft (H : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  fun a b => ∑ i, H (i,a) (i,b)

def ptRight (H : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun i j => ∑ a, H (i,a) (j,a)

def flip (H : Matrix (α × β) (α × β) ℂ) : Matrix (β × α) (β × α) ℂ :=
  H.submatrix Prod.swap Prod.swap

omit [DecidableEq α] in
theorem quad_eq_dot (A : Matrix α α ℂ) (z : α → ℂ) : quad A z = star z ⬝ᵥ (A *ᵥ z) := by
  simp [quad, dotProduct, Matrix.mulVec, Pi.star_apply, mul_sum, mul_assoc]

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem compress_hermitian (H : Matrix (α × β) (α × β) ℂ) (hH : H.IsHermitian) (z : α → ℂ) :
    (compress H z).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  simp only [compress, quad, star_sum, star_mul, starRingEnd_apply, star_star]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [hH.apply (i,a) (j,b)]
  ring

omit [DecidableEq α] [DecidableEq β] in
theorem compress_quad (H : Matrix (α × β) (α × β) ℂ) (z : α → ℂ) (y : β → ℂ) :
    quad (compress H z) y = quad H (fun p => z p.1 * y p.2) := by
  simp only [quad, compress, Fintype.sum_prod_type, map_mul, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a : β, ∑ i : α, ∑ b : β, ∑ j : α,
      conj (y a) * (conj (z i) * H (i,a) (j,b) * z j) * y b := by
      apply sum_congr rfl; intro a _; rw [sum_comm]
    _ = ∑ i : α, ∑ a : β, ∑ b : β, ∑ j : α,
      conj (y a) * (conj (z i) * H (i,a) (j,b) * z j) * y b := by rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro a _
      rw [sum_comm]
      apply sum_congr rfl; intro j _
      apply sum_congr rfl; intro b _
      ring

omit [DecidableEq α] [DecidableEq β] in
theorem compress_psd (H : Matrix (α × β) (α × β) ℂ) (hH : H.IsHermitian) (hBP : BP H) (z : α → ℂ) :
    (compress H z).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (compress_hermitian H hH z)
  intro y
  rw [← quad_eq_dot, compress_quad]
  exact (Complex.nonneg_iff).2 ⟨hBP z y, by
    rw [← compress_quad, quad_eq_dot]
    exact ((compress_hermitian H hH z).im_star_dotProduct_mulVec_self y).symm⟩

theorem psd_trace_sq_formula (A : Matrix α α ℂ) (hA : A.PosSemidef) :
    (trace (A*A)).re = ∑ i, (hA.1.eigenvalues i)^2 := by
  have ht : trace (A*A) = ∑ i, ((hA.1.eigenvalues i : ℂ)^2) := by
    conv_lhs => rw [hA.1.spectral_theorem]
    rw [← map_mul]
    simp only [Unitary.conjStarAlgAut_apply]
    rw [trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
    simp [diagonal_mul_diagonal, pow_two]
  rw [ht]
  simp [Complex.mul_re, pow_two]

theorem psd_trace_bound (A : Matrix α α ℂ) (hA : A.PosSemidef) :
    (trace (A*A)).re ≤ ((trace A).re)^2 := by
  rw [psd_trace_sq_formula A hA, hA.1.trace_eq_sum_eigenvalues]
  simpa using sum_sq_le_sq_sum_of_nonneg (s := univ) (fun i _ => hA.eigenvalues_nonneg i)

end
end SongChen
