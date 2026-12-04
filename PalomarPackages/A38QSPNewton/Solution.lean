module

public import A38Proof
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
namespace A38Registry
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix

/-! The arbitrary independent raw physical product used in the theorem type
is a primitive natural-number recursion. Prove its equality to the complete
checked model, then use actual Chebyshev coefficient uniqueness. -/
private def recHalf (m : ℕ) (θ : ℝ) (φ : ℕ → ℝ) : A38.M2 :=
  Nat.rec (motive := fun _ => A38.M2) (1 : A38.M2)
    (fun j H => A38.Rz (φ (j+1)) * A38.W θ * H) m

private theorem recHalf_eq (m : ℕ) (θ : ℝ) (φ : ℕ → ℝ) :
    recHalf m θ φ = A38.half m θ φ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change A38.Rz (φ (m+1)) * A38.W θ * recHalf m θ φ =
      A38.Rz (φ (m+1)) * A38.W θ * A38.half m θ φ
    rw [ih]

private def recResponse (m : ℕ) (θ : ℝ) (φ : A38.Phase m) : ℝ :=
  ((recHalf m θ (A38.extend φ) * A38.Rz (2*A38.extend φ 0) *
      (recHalf m θ (A38.extend φ))ᵀ) 0 0).im

private theorem recResponse_eq (m : ℕ) (θ : ℝ) (φ : A38.Phase m) :
    recResponse m θ φ = A38.response m θ (A38.extend φ) := by
  simp only [recResponse, recHalf_eq, A38.response, A38.qsp]

/-- The literal finite-dimensional symmetric-QSP Newton obstruction.
All physical matrices, target polynomials and actual response synthesis are
independent of the candidate proof declarations. The map F is required to
be the unique response coefficient map on every phase vector. -/
theorem palomar_main_result (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : Fin (m+1) → ℝ,
      let P := Fin (m+1) → ℝ
      let M := Matrix (Fin 2) (Fin 2) ℂ
      let Rz : ℝ → M := fun a =>
        !![(Real.cos a : ℂ)+Complex.I*(Real.sin a : ℂ), 0;
           0, (Real.cos a : ℂ)-Complex.I*(Real.sin a : ℂ)]
      let W : ℝ → M := fun θ =>
        !![(Real.cos θ : ℂ), Complex.I*(Real.sin θ : ℂ);
           Complex.I*(Real.sin θ : ℂ), (Real.cos θ : ℂ)]
      let extPhase : P → ℕ → ℝ := fun φ j =>
        if h : j < m+1 then φ ⟨j,h⟩ else 0
      let V : ℝ → P → M := fun θ φ =>
        Nat.rec (motive := fun _ => M) (1 : M)
          (fun j H => Rz (extPhase φ (j+1)) * W θ * H) m
      let g : ℝ → P → ℝ := fun θ φ =>
        ((V θ φ * Rz (2*extPhase φ 0) * (V θ φ)ᵀ) 0 0).im
      let synth : P → ℝ → ℝ := fun v θ =>
        ∑ j : Fin (m+1), v j * Real.cos (2*(j.val : ℝ)*θ)
      let f : ℝ[X] :=
        ∑ j : Fin (m+1), c j • Polynomial.Chebyshev.T ℝ (2*(j.val : ℤ))
      c (Fin.last m) ≠ 0 ∧ f.natDegree = 2*m ∧
      (∀ x : ℝ, f.eval (-x) = f.eval x) ∧
      (∀ x ∈ Set.Icc (-1:ℝ) 1, |f.eval x| < ε ∧ |f.eval x| < 1) ∧
      ∃ F : P → P,
        (∀ φ θ, synth (F φ) θ = g θ φ) ∧
        (∀ H : P → P, (∀ φ θ, synth (H φ) θ = g θ φ) → H = F) ∧
        HasFDerivAt F ((2:ℝ) • ContinuousLinearMap.id ℝ P) 0 ∧ F 0 = 0 ∧
        (∀ ψ : P, fderiv ℝ F 0 (ψ-0) = c-F 0 ↔ ψ = (1/2:ℝ) • c) ∧
        g (Real.pi/4) ((1/2:ℝ) • c) = 1 ∧
        (∀ v : P, fderiv ℝ F ((1/2:ℝ) • c) v ≠ c-F ((1/2:ℝ) • c)) ∧
        (∀ ψ : P, ¬(fderiv ℝ F ((1/2:ℝ) • c) (ψ-(1/2:ℝ) • c) =
                    c-F ((1/2:ℝ) • c))) := by
  obtain ⟨m,hm,c,htop,hdeg,heven,hbound,hder,hzero,hfirst,hsat,hfail,hlast⟩ :=
    A38.newton_failure_arbitrarily_small ε hε
  refine ⟨m,hm,c,htop,hdeg,heven,hbound,A38.coeffMap m,?_,?_,
    hder,hzero,hfirst,?_,hfail,hlast⟩
  · intro φ θ
    change A38.synth m (A38.coeffMap m φ) θ = recResponse m θ φ
    rw [recResponse_eq]
    exact A38.coeffMap_response m φ θ
  · intro H hH
    funext φ
    apply A38.synth_injective m (H φ) (A38.coeffMap m φ)
    intro θ
    have h := hH φ θ
    change A38.synth m (H φ) θ = recResponse m θ φ at h
    rw [recResponse_eq] at h
    exact h.trans (A38.coeffMap_response m φ θ).symm
  · change recResponse m (Real.pi/4) ((1/2:ℝ) • c) = 1
    rw [recResponse_eq]
    exact hsat

#print axioms palomar_main_result

end
end A38Registry
