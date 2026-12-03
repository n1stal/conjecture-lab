module
public import Detector

@[expose] public section
open Matrix Finset Filter
open D5.S3.Resource.CompositeCones
open scoped Topology ComplexOrder ComplexConjugate BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PPTBoundary
noncomputable section
variable {K : Type*} [Fintype K] [DecidableEq K]

theorem witness_normSq_le_distance (X Y : Matrix K K ℂ) (p q : K) :
    ‖(X-Y) p q‖^2 ≤ hsDistSq X Y := by
  rw [hsDistSq,hsNormSq_sum]
  exact (Finset.single_le_sum (s:=univ) (fun j _ => sq_nonneg ‖(X-Y) p j‖) (mem_univ q)).trans
    (Finset.single_le_sum (s:=univ) (fun i _ => sum_nonneg (fun j _ => sq_nonneg ‖(X-Y) i j‖)) (mem_univ p))

theorem mirror_continuous : Continuous (mirror (K:=K)) := by
  unfold mirror
  fun_prop

theorem purity_continuous_matrix : Continuous (purity (K:=K)) := by
  unfold purity
  apply Complex.continuous_re.comp
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  fun_prop

theorem mirror_pure {X : Matrix K K ℂ} (tx : X.trace=1)
    (hd : 1 < (Fintype.card K:ℝ)) (hp : purity X = ((Fintype.card K:ℝ)-1)⁻¹) :
    (mirror X).trace = 1 ∧ purity (mirror X) = 1 := by
  let d : ℝ := Fintype.card K
  have hdi : ((Fintype.card K:ℕ):ℂ) = (d:ℂ) := by simp [d]
  have hnew : (d-1)^2 * (d-1)⁻¹ = d-1 := by
    have hi : d-1≠0 := by dsimp [d]; linarith
    rw [pow_two,mul_assoc,mul_inv_cancel₀ hi,mul_one]
  constructor
  · simp only [mirror,trace_sub,trace_smul,tx,Matrix.trace_one,Complex.real_smul,smul_eq_mul,mul_one,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_one]; ring
  · unfold purity mirror
    simp only [sub_mul,mul_sub,mul_one,one_mul,trace_sub,trace_smul,smul_mul_assoc,
      mul_smul_comm,Matrix.trace_one,tx,Complex.sub_re,Complex.smul_re,Complex.one_re,Complex.natCast_re]
    simp only [smul_eq_mul]; change d - (d-1)*1 - (d-1)*(1-(d-1)*purity X)=1
    change purity X=(d-1)⁻¹ at hp
    rw [hp]; nlinarith [hnew]

/-- If any sequence of entangled densities tends to the closed-ball boundary, every
sequence of normalized detecting witnesses converges to its unique tangent normal. -/
theorem tangency_normal_limit {m n : ℕ} (hd : 1<((m*n:ℕ):ℝ))
    {X W : ℕ → Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ}
    {X0 : Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ}
    (hx : Tendsto X atTop (𝓝 X0)) (hp : purity X0 = (((m*n:ℕ):ℝ)-1)⁻¹)
    (h : ∀ i, (X i).IsHermitian ∧ (X i).trace=1 ∧ (W i).IsHermitian ∧
      (W i).trace=1 ∧ blockPositive (W i) ∧ ((X i)*(W i)).trace.re<0) :
    Tendsto W atTop (𝓝 (mirror X0)) := by
  let d : ℝ := ((m*n:ℕ):ℝ)
  have hc : Tendsto (fun i => (d-1)^2 * (purity (X i)-(d-1)⁻¹)) atTop (𝓝 0) := by
    have hlim := (purity_continuous_matrix.tendsto X0).comp hx
    have he : (d-1)^2 * (purity X0 - (d-1)⁻¹)=0 := by rw [hp]; simp [d]
    rw [← he]; exact tendsto_const_nhds.mul (hlim.sub tendsto_const_nhds)
  have hdiff : Tendsto (fun i => W i - mirror (X i)) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr; intro p
    apply tendsto_pi_nhds.mpr; intro q
    change Tendsto (fun i => (W i-mirror (X i)) p q) atTop (𝓝 0)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hs : Tendsto (fun i => ‖(W i-mirror (X i)) p q‖^2) atTop (𝓝 0) :=
      squeeze_zero (fun i => sq_nonneg _) (fun i =>
        (witness_normSq_le_distance _ _ p q).trans
          (normalized_witness_proximity hd (h i).1 (h i).2.2.1 (h i).2.1 (h i).2.2.2.1
            (h i).2.2.2.2.1 (h i).2.2.2.2.2).le) hc
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp hs
  have he := hdiff.add ((mirror_continuous.tendsto X0).comp hx)
  simpa using he

#print axioms tangency_normal_limit
end
end PPTBoundary
