module

public import OriginRoots
public import OriginLine
public import OriginCircleComplex

@[expose] public section

noncomputable section

namespace Erdos1976Origin

open Polynomial

/-- Every connected subset of the actual closed unit lemniscate containing zero misses
the circle of radius r with r^7=2. -/
theorem no_connected_escape (r : ℝ) (hr : 0<r) (hr7 : r^7=2)
    (C : Set ℂ) (hC : IsConnected C) (h0 : (0:ℂ)∈C)
    (hsub : ∀ z∈C, ‖witness.eval z‖≤1)
    (z : ℂ) (hz : z∈C) : ‖z‖≠r := by
  have hsub' (a : ℂ) (ha : a∈C) : ‖P a‖≤1 := by
    have h := hsub a ha
    simpa [eval_witness] using h
  have hleft : z.re<cutX := by
    by_contra! hh
    have hi : cutX∈Set.Icc (Complex.re (0:ℂ)) (Complex.re z) := by
      refine ⟨?_,hh⟩
      simpa using cutX_pos.le
    obtain ⟨a,ha,har⟩ := hC.isPreconnected.intermediate_value h0 hz
      Complex.continuous_re.continuousOn hi
    exact (not_lt_of_ge (hsub' a ha)) (line_forbidden a har)
  intro he
  exact (not_lt_of_ge (hsub' z hz)) (circle_forbidden r hr hr7 z he hleft.le)

/-- Literal continuous path formulation on [0,1]. -/
theorem no_path_escape (r : ℝ) (hr : 0<r) (hr7 : r^7=2)
    (γ : ℝ→ℂ) (hc : ContinuousOn γ (Set.Icc 0 1)) (h0 : γ 0=0)
    (hsub : ∀ s∈Set.Icc (0:ℝ) 1, ‖witness.eval (γ s)‖≤1) :
    ‖γ 1‖≠r := by
  let C := γ '' Set.Icc (0:ℝ) 1
  have hC : IsConnected C := (isConnected_Icc (show (0:ℝ)≤1 by norm_num)).image γ hc
  have hm : (0:ℂ)∈C := ⟨0,by norm_num,h0⟩
  have hsub' : ∀ z∈C, ‖witness.eval z‖≤1 := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := hz
    exact hsub s hs
  exact no_connected_escape r hr hr7 C hC hm hsub' _ ⟨1,by norm_num,rfl⟩

/-- Actual monic degree-seven counterexample to Erdős's 1976 p.349 conjecture.
All complex roots lie on the circle, the closed unit lemniscate contains zero,
and no connected subset from zero meets the conjectured radius. -/
theorem erdos1976_origin_radius_counterexample :
    ∃ f : ℂ[X], f.Monic ∧ f.natDegree=7 ∧ (∀ z : ℂ,f.eval z=0→‖z‖=1) ∧
      ‖f.eval 0‖≤1 ∧ ∀ r : ℝ, 0<r → r^7=2 →
        ∀ C : Set ℂ, IsConnected C → (0:ℂ)∈C →
          (∀ z∈C, ‖f.eval z‖≤1) → ∀ z∈C, ‖z‖≠r := by
  refine ⟨witness,witness_monic,witness_degree,witness_roots_unit,?_,no_connected_escape⟩
  simp [eval_witness]

/-- In the original quantified path formulation, even at the closed boundary level. -/
theorem erdos1976_origin_path_conjecture_false :
    ¬ (∀ (n : ℕ) (f : ℂ[X]) (r : ℝ), 0<n → f.Monic → f.natDegree=n →
      (∀ z : ℂ, f.eval z=0→‖z‖=1) → 0<r → r^n=2 →
      ∃ γ : ℝ→ℂ, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0=0 ∧ ‖γ 1‖=r ∧
        (∀ s∈Set.Icc (0:ℝ) 1, ‖f.eval (γ s)‖≤1)) := by
  intro h
  obtain ⟨r,hrlo,hrhi,hr7'⟩ := root_between (f := fun x : ℝ => x^7-2)
    (by fun_prop) (a:=1) (b:=2) (by norm_num) (by norm_num) (by norm_num)
  have hr : 0<r := by linarith
  have hr7 : r^7=2 := by linarith
  obtain ⟨γ,hc,h0,h1,hsub⟩ := h 7 witness r (by decide) witness_monic witness_degree
    witness_roots_unit hr hr7
  exact no_path_escape r hr hr7 γ hc h0 hsub h1

#print axioms erdos1976_origin_radius_counterexample
#print axioms erdos1976_origin_path_conjecture_false

end Erdos1976Origin
