module
public import PhysicalPauli

@[expose] public section
/-! Literal tensor products, not sequential composition. -/
namespace C19
noncomputable section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

abbrev Words (h : ℕ) := Fin h → Letter
abbrev Hidden (h : ℕ) := Fin h → PIdx

def jointChoi {h : ℕ} (p : Fin h → PIdx → ℝ) : Op (Words h) := fun u v =>
  ∏ i, normalizedChoi (pauliChannel (p i)) (u i) (v i)

def jointBell (h : ℕ) : Matrix (Words h) (Hidden h) ℂ := fun u a =>
  ∏ i, bell (u i) (a i)

def jointProb {h : ℕ} (p : Fin h → PIdx → ℝ) (a : Hidden h) : ℝ :=
  ∏ i, p i (a i)

theorem jointProb_nonneg {h : ℕ} (p : Fin h → PIdx → ℝ)
    (hp : ∀ i, Prob4 (p i)) (a : Hidden h) : 0 ≤ jointProb p a :=
  Finset.prod_nonneg (fun i _ => (hp i).1 (a i))

theorem jointProb_pos {h : ℕ} (p : Fin h → PIdx → ℝ)
    (hp : ∀ i, FullProb4 (p i)) (a : Hidden h) : 0 < jointProb p a :=
  Finset.prod_pos (fun i _ => (hp i).2 (a i))

theorem jointProb_sum {h : ℕ} (p : Fin h → PIdx → ℝ)
    (hp : ∀ i, Prob4 (p i)) : (∑ a, jointProb p a) = 1 := by
  unfold jointProb
  rw [← Fintype.prod_sum]
  simp [fun i => (hp i).2]

theorem jointBell_left (h : ℕ) : (jointBell h)ᴴ * jointBell h = 1 := by
  classical
  ext a b
  change (∑ u : Words h, star (∏ i, bell (u i) (a i)) *
      ∏ i, bell (u i) (b i)) = _
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin h) (u : Letter) => star (bell u (a i)) * bell u (b i))]
  have hinner (i : Fin h) :
      (∑ u : Letter, star (bell u (a i)) * bell u (b i)) =
        if a i = b i then 1 else 0 := by
    have := congrArg (fun M : Op PIdx => M (a i) (b i)) bell_left
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  simp_rw [hinner]
  by_cases hab : a = b
  · subst b; simp [Matrix.one_apply]
  · have hne : ∃ i, a i ≠ b i := by
      by_contra! h'; exact hab (funext h')
    obtain ⟨i, hi⟩ := hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simp [Matrix.one_apply, hab]

theorem jointBell_right (h : ℕ) : jointBell h * (jointBell h)ᴴ = 1 := by
  classical
  ext u v
  change (∑ a : Hidden h, (∏ i, bell (u i) (a i)) *
      star (∏ i, bell (v i) (a i))) = _
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin h) (a : PIdx) => bell (u i) a * star (bell (v i) a))]
  have hinner (i : Fin h) :
      (∑ a : PIdx, bell (u i) a * star (bell (v i) a)) =
        if u i = v i then 1 else 0 := by
    have := congrArg (fun M : Op Letter => M (u i) (v i)) bell_right
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  simp_rw [hinner]
  by_cases huv : u = v
  · subst v; simp [Matrix.one_apply]
  · have hne : ∃ i, u i ≠ v i := by
      by_contra! h'; exact huv (funext h')
    obtain ⟨i, hi⟩ := hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simp [Matrix.one_apply, huv]

theorem jointChoi_diagonal {h : ℕ} (p : Fin h → PIdx → ℝ) :
    jointChoi p = jointBell h * Matrix.diagonal (fun a => (jointProb p a : ℂ)) * (jointBell h)ᴴ := by
  classical
  ext u v
  simp only [jointChoi, choi_pauli, mul_diag_adj_entry,
    jointBell, jointProb, Complex.ofReal_prod, star_prod]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.prod_mul_distrib]

theorem jointChoi_psd {h : ℕ} (p : Fin h → PIdx → ℝ) (hp : ∀ i, Prob4 (p i)) :
    (jointChoi p).PosSemidef := by
  rw [jointChoi_diagonal]
  exact (Matrix.PosSemidef.diagonal (fun a => Complex.zero_le_real.mpr
    (jointProb_nonneg p hp a))).mul_mul_conjTranspose_same _

theorem jointBell_adj_mulVec_inj (h : ℕ) :
    Function.Injective ((jointBell h)ᴴ).mulVec := by
  intro v w hv
  have he := congrArg (fun z => jointBell h *ᵥ z) hv
  simpa [Matrix.mulVec_mulVec, jointBell_right] using he

theorem jointChoi_posDef {h : ℕ} (p : Fin h → PIdx → ℝ) (hp : ∀ i, FullProb4 (p i)) :
    (jointChoi p).PosDef := by
  rw [jointChoi_diagonal]
  have hd : (Matrix.diagonal (fun a => (jointProb p a:ℂ))).PosDef :=
    Matrix.PosDef.diagonal (fun a => Complex.zero_lt_real.mpr (jointProb_pos p hp a))
  simpa only [Matrix.conjTranspose_conjTranspose] using
    hd.conjTranspose_mul_mul_same (B := (jointBell h)ᴴ) (jointBell_adj_mulVec_inj h)

theorem jointChoi_trace {h : ℕ} (p : Fin h → PIdx → ℝ) (hp : ∀ i, Prob4 (p i)) :
    (jointChoi p).trace = 1 := by
  rw [jointChoi_diagonal, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    jointBell_left, Matrix.one_mul, Matrix.trace_diagonal, ← Complex.ofReal_sum,
    jointProb_sum p hp]
  norm_num

theorem jointChoi_purity {h : ℕ} (p : Fin h → PIdx → ℝ) :
    (jointChoi p * jointChoi p).trace.re = ∑ a, jointProb p a ^ 2 := by
  rw [jointChoi_diagonal]
  have he : jointBell h * Matrix.diagonal (fun a => (jointProb p a:ℂ)) *
      (jointBell h)ᴴ * (jointBell h * Matrix.diagonal (fun a => (jointProb p a:ℂ)) *
      (jointBell h)ᴴ) =
      jointBell h * (Matrix.diagonal (fun a => (jointProb p a:ℂ)) *
        Matrix.diagonal (fun a => (jointProb p a:ℂ))) * (jointBell h)ᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((jointBell h)ᴴ) (jointBell h), jointBell_left,
      Matrix.one_mul]
  rw [he, Matrix.trace_mul_comm, ← Matrix.mul_assoc, jointBell_left,
    Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp [Complex.re_sum, pow_two]

theorem jointProb_purity_product {h : ℕ} (p : Fin h → PIdx → ℝ) :
    (∑ a, jointProb p a ^ 2) = ∏ i, ∑ j, p i j ^ 2 := by
  simp only [jointProb, pow_two, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin h) (j : PIdx) => p i j * p i j)).symm

#print axioms jointChoi_diagonal
#print axioms jointChoi_trace
#print axioms jointChoi_purity
end
end C19
