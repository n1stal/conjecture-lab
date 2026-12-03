module
public import LimitNormal
public import LocalContact

@[expose] public section
open Matrix Finset Filter
open D5.S3.Resource.CompositeCones
open scoped Topology ComplexOrder ComplexConjugate BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PPTBoundary
noncomputable section
variable {m n : ℕ}
local notation "A" => Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ

theorem blockPositive_limit {W : ℕ → A} {W0 : A} (h : Tendsto W atTop (𝓝 W0))
    (hb : ∀ i, blockPositive (W i)) : blockPositive W0 := by
  intro a b
  let z : Fin m × Fin n → ℂ := fun p => a p.1 * b p.2
  let f : A → ℝ := fun H => (star z ⬝ᵥ (H *ᵥ z)).re
  have c : Continuous f := by
    dsimp [f,Matrix.mulVec,dotProduct]
    fun_prop
  exact ge_of_tendsto' ((c.tendsto W0).comp h) (fun i => hb i a b)

/-- Every closest limiting PPT-entangled state has a specific, trace-normalized,
Frobenius-saturating block-positive normal. Any trace-normalized Hermitian
detector chosen at each step converges to that same normal. -/
theorem contact_unique_normal (hd : 1<((m*n:ℕ):ℝ))
    {X : ℕ → A} {X0 : A} (hx : Tendsto X atTop (𝓝 X0))
    (hp : purity X0 = (((m*n:ℕ):ℝ)-1)⁻¹)
    (h : ∀ i, PPTEntangled (X i)) :
    (mirror X0).IsHermitian ∧ (mirror X0).trace=1 ∧
    blockPositive (mirror X0) ∧ purity (mirror X0)=1 ∧
    ∀ W : ℕ → A, (∀ i, (W i).IsHermitian ∧ (W i).trace=1 ∧
        blockPositive (W i) ∧ ((X i)*(W i)).trace.re<0) →
      Tendsto W atTop (𝓝 (mirror X0)) := by
  have trace_cont : Continuous (fun B : A => B.trace) := by
    simp only [Matrix.trace,Matrix.diag]; fun_prop
  have ht : X0.trace = 1 := tendsto_nhds_unique ((trace_cont.tendsto X0).comp hx)
    (by simpa only [Function.comp_def,funext (fun i => (h i).1)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 1)))
  have hj : X0.IsHermitian := by
    change X0ᴴ=X0
    have c : Continuous (fun B : A => Bᴴ) := by
      apply continuous_pi; intro i; apply continuous_pi; intro j
      change Continuous (fun B : A => conj (B j i)); fun_prop
    exact tendsto_nhds_unique ((c.tendsto X0).comp hx) (by
      simpa only [Function.comp_def,funext (fun i => (h i).2.1.isHermitian.eq)] using hx)
  have hh : (mirror X0).IsHermitian := by unfold mirror Matrix.IsHermitian; simp [hj.eq]
  have hd' : 1<(Fintype.card (Fin m×Fin n):ℝ) := by simpa using hd
  have hp' : purity X0 = ((Fintype.card (Fin m×Fin n):ℝ)-1)⁻¹ := by simpa using hp
  obtain ⟨hm1,hm2⟩ := mirror_pure ht hd' hp'
  have hl : ∀ W : ℕ → A, (∀ i, (W i).IsHermitian ∧ (W i).trace=1 ∧
        blockPositive (W i) ∧ ((X i)*(W i)).trace.re<0) →
      Tendsto W atTop (𝓝 (mirror X0)) := fun W hw =>
    tangency_normal_limit hd hx hp (fun i => ⟨(h i).2.1.isHermitian,(h i).1,hw i⟩)
  choose W hw using fun i => normalized_detector_exists (h i).2.1 (h i).2.2.2
  exact ⟨hh,hm1,blockPositive_limit (hl W hw) (fun i => (hw i).2.2.1),hm2,hl⟩

#print axioms contact_unique_normal
end
end PPTBoundary

