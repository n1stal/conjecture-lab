module
public import A38Proof.TargetPoly
public import A38Proof.FamilyPulse

@[expose] public section
open Polynomial
namespace A38
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
noncomputable section

/-- Full negative answer for zero-start undamped Newton (actual symmetric QSP).
Counterexamples have arbitrarily small supnorm, true even polynomial degree,
zero first iterate uniqueness, and inconsistent second linear system. -/
theorem newton_failure_arbitrarily_small (ε:ℝ) (hε:0<ε) :
    ∃ m:ℕ, 0<m ∧ ∃ c:Phase m,
      c (Fin.last m) ≠ 0 ∧
      (targetPoly m c).natDegree=2*m ∧
      (∀ x:ℝ, (targetPoly m c).eval (-x)=(targetPoly m c).eval x) ∧
      (∀ x∈Set.Icc (-1:ℝ) 1,
          |(targetPoly m c).eval x|<ε ∧ |(targetPoly m c).eval x|<1) ∧
      HasFDerivAt (coeffMap m) ((2:ℝ) • ContinuousLinearMap.id ℝ (Phase m)) 0 ∧
      coeffMap m 0=0 ∧
      (∀ ψ:Phase m, NewtonStep m c 0 ψ ↔ ψ=(1/2:ℝ) • c) ∧
      response m theta0 (extend ((1/2:ℝ) • c))=1 ∧
      (∀ v:Phase m, fderiv ℝ (coeffMap m) ((1/2:ℝ) • c) v ≠
                    c-coeffMap m ((1/2:ℝ) • c)) ∧
      (∀ ψ:Phase m, ¬NewtonStep m c ((1/2:ℝ) • c) ψ) := by
  obtain ⟨r,R,hR,hB⟩:=familyBound_arbitrarily_small (min ε 1) (by positivity)
  let m:=familyM r R
  let c:=familyVector r R
  have hm:0<m:=by unfold m familyM; omega
  have htop:c (Fin.last m)≠0:=familyVector_top r R
  have hs : ∀ θ, |synth m c θ|<min ε 1 := fun θ=>(familyVector_bound r R hR θ).trans_lt hB
  have hsat:response m theta0 (extend ((1/2:ℝ) • c))=1:=family_first_saturates r R hR
  have hgoal:synth m c theta0<1 :=
    (le_abs_self _).trans_lt ((hs theta0).trans_le (min_le_right _ _))
  have hfail:=inconsistent_at_saturation m ((1/2:ℝ) • c) c theta0 hsat hgoal
  refine ⟨m,hm,c,htop,targetPoly_degree m c htop,targetPoly_even m c,
    ?_,coeffMap_deriv0 m,coeffMap_zero m,first_newton_step m c,hsat,hfail,?_⟩
  · intro x hx
    have h:=poly_sup_of_synth m c (min ε 1) hs x hx
    exact ⟨h.trans_le (min_le_left _ _),h.trans_le (min_le_right _ _)⟩
  · intro ψ h
    exact hfail (ψ-(1/2:ℝ) • c) h

#print axioms newton_failure_arbitrarily_small
end
end A38
