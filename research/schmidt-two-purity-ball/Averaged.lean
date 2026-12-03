module
public import Frob
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SongChen
noncomputable section
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
theorem trace_compress (H : Matrix (α × β) (α × β) ℂ) (z : α → ℂ) :
    trace (compress H z) = quad (ptRight H) z := by
  simp only [trace, diag_apply, compress, quad, ptRight, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_comm]

omit [DecidableEq α] [DecidableEq β] in
theorem trace_ptRight (H : Matrix (α × β) (α × β) ℂ) : trace (ptRight H) = trace H := by
  simp [trace, ptRight, Fintype.sum_prod_type]

omit [DecidableEq β] in
theorem mean_trace_compress_sq (H : Matrix (α × β) (α × β) ℂ) :
    correctedMean (fun z => trace (compress H z) * trace (compress H z)) =
      trace H * trace H + trace (ptRight H * ptRight H) := by
  simp only [trace_compress, correctedMean_quad_mul, trace_ptRight]

omit [DecidableEq β] in
theorem mean_trace_compress_mul (H : Matrix (α × β) (α × β) ℂ) :
    correctedMean (fun z => trace (compress H z * compress H z)) =
      trace (ptLeft H * ptLeft H) + trace (H*H) := by
  let B (a b : β) : Matrix α α ℂ := fun i j => H (i,a) (j,b)
  calc
    _ = ∑ a : β, ∑ b : β, correctedMean (fun z : α → ℂ =>
      quad (B a b) z * quad (B b a) z) := by
      simp only [trace, diag_apply, Matrix.mul_apply, correctedMean_sum, compress]
      rfl
    _ = _ := by
      simp only [correctedMean_quad_mul, sum_add_distrib]
      congr 1
      change (∑ a : β, ∑ b : β, ∑ i : α, ∑ j : α, H (i,a) (j,b) * H (j,b) (i,a)) = _
      simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      calc
        _ = ∑ a : β, ∑ i : α, ∑ b : β, ∑ j : α, H (i,a) (j,b) * H (j,b) (i,a) := by
          apply sum_congr rfl; intro a _; rw [sum_comm]
        _ = ∑ i : α, ∑ a : β, ∑ b : β, ∑ j : α, H (i,a) (j,b) * H (j,b) (i,a) := by rw [sum_comm]
        _ = _ := by
          apply sum_congr rfl; intro i _
          apply sum_congr rfl; intro a _
          rw [sum_comm]

def deficit (H : Matrix (α × β) (α × β) ℂ) (z : α → ℂ) : ℂ :=
  trace (compress H z) * trace (compress H z) - trace (compress H z * compress H z)

omit [DecidableEq β] in
theorem correctedMean_deficit (H : Matrix (α × β) (α × β) ℂ) :
    correctedMean (deficit H) = trace H * trace H + trace (ptRight H * ptRight H) -
      (trace (ptLeft H * ptLeft H) + trace (H*H)) := by
  unfold deficit
  rw [correctedMean_sub, mean_trace_compress_sq, mean_trace_compress_mul]

theorem trace_im_zero (A : Matrix α α ℂ) (hA : A.IsHermitian) : (trace A).im = 0 := by
  rw [hA.trace_eq_sum_eigenvalues]
  simp

omit [DecidableEq α] in
theorem deficit_re_nonneg (H : Matrix (α × β) (α × β) ℂ) (hH : H.IsHermitian) (hp : BP H)
    (z : α → ℂ) : 0 ≤ (deficit H z).re := by
  have hc := compress_psd H hH hp z
  have ht := trace_im_zero (compress H z) hc.1
  have hb := psd_trace_bound _ hc
  simp only [deficit, Complex.sub_re, Complex.mul_re, ht, mul_zero, sub_zero]
  nlinarith

omit [DecidableEq α] [DecidableEq β] in
theorem BP_flip (H : Matrix (α × β) (α × β) ℂ) (hp : BP H) : BP (flip H) := by
  intro y z
  have hu := hp z y
  unfold quad flip at *
  simp only [submatrix_apply, Fintype.sum_prod_type, Prod.swap_prod_mk, map_mul] at *
  have he : (∑ i : β, ∑ a : α, ∑ j : β, ∑ b : α,
      conj (y i) * conj (z a) * H (a,i) (b,j) * (y j * z b)) =
      (∑ a : α, ∑ i : β, ∑ b : α, ∑ j : β,
      conj (z a) * conj (y i) * H (a,i) (b,j) * (z b * y j)) := by
    rw [sum_comm]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro i _
    rw [sum_comm]
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro j _
    ring
  rwa [he]

omit [DecidableEq α] [DecidableEq β] in
theorem trace_flip (H : Matrix (α × β) (α × β) ℂ) : trace (flip H) = trace H := by
  simp only [trace, diag_apply, flip, submatrix_apply, Fintype.sum_prod_type, Prod.swap_prod_mk]
  rw [sum_comm]

omit [DecidableEq α] [DecidableEq β] in
theorem trace_flip_mul (H : Matrix (α × β) (α × β) ℂ) : trace (flip H * flip H) = trace (H*H) := by
  change trace (H.submatrix Prod.swap Prod.swap * H.submatrix Prod.swap Prod.swap) = _
  have he := Matrix.submatrix_mul_equiv H H Prod.swap (Equiv.prodComm _ _) Prod.swap
  simp only [Equiv.coe_prodComm] at he
  rw [he]
  exact trace_flip (H*H)

theorem mean_deficits_sum (H : Matrix (α × β) (α × β) ℂ) :
    correctedMean (deficit H) + correctedMean (deficit (flip H)) =
      2 * (trace H * trace H - trace (H*H)) := by
  rw [correctedMean_deficit, correctedMean_deficit, trace_flip, trace_flip_mul]
  have hl : ptLeft (flip H) = ptRight H := rfl
  have hr : ptRight (flip H) = ptLeft H := rfl
  rw [hl, hr]
  ring

theorem frobenius_bound (H : Matrix (α × β) (α × β) ℂ) (hH : H.IsHermitian) (hp : BP H) :
    (trace (H*H)).re ≤ ((trace H).re)^2 := by
  have ha := correctedMean_re_nonneg (deficit H) (deficit_re_nonneg H hH hp)
  have hb := correctedMean_re_nonneg (deficit (flip H)) (deficit_re_nonneg (flip H) (hH.submatrix Prod.swap) (BP_flip H hp))
  have he := congrArg Complex.re (mean_deficits_sum H)
  have ht := trace_im_zero H hH
  simp [Complex.mul_re, Complex.sub_re, ht] at he
  nlinarith

theorem equality_mean_zero (H : Matrix (α × β) (α × β) ℂ) (hH : H.IsHermitian) (hp : BP H)
    (heq : (trace (H*H)).re = ((trace H).re)^2) : (correctedMean (deficit H)).re = 0 := by
  have ha := correctedMean_re_nonneg (deficit H) (deficit_re_nonneg H hH hp)
  have hb := correctedMean_re_nonneg (deficit (flip H)) (deficit_re_nonneg (flip H) (hH.submatrix Prod.swap) (BP_flip H hp))
  have he := congrArg Complex.re (mean_deficits_sum H)
  have ht := trace_im_zero H hH
  simp [Complex.mul_re, Complex.sub_re, ht, heq, pow_two] at he
  linarith

theorem equality_basis (H : Matrix (α × β) (α × β) ℂ) (hH : H.IsHermitian) (hp : BP H)
    (heq : (trace (H*H)).re = ((trace H).re)^2) (i : α) :
    (trace (compress H (Pi.single i 1) * compress H (Pi.single i 1))).re =
      ((trace (compress H (Pi.single i 1))).re)^2 := by
  have hz := correctedMean_re_zero_basis (deficit H) (deficit_re_nonneg H hH hp) (equality_mean_zero H hH hp heq) i
  have ht := trace_im_zero _ (compress_hermitian H hH (Pi.single i 1))
  simp only [deficit, Complex.sub_re, Complex.mul_re, ht, mul_zero, sub_zero] at hz
  nlinarith

end
end SongChen
