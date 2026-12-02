module
public import Certificate
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
@[expose] public section
namespace ChromaticLog
open Polynomial
open Filter Topology

theorem log_poly_second (P : Polynomial ℝ) (x : ℝ) (hx : P.eval x ≠ 0) :
    iteratedDeriv 2 (fun t => Real.log (P.eval t)) x =
      (P.derivative.derivative.eval x * P.eval x - (P.derivative.eval x)^2)/(P.eval x)^2 := by
  have hn : ∀ᶠ t in 𝓝 x, P.eval t ≠ 0 := (P.hasDerivAt x).continuousAt.eventually_ne hx
  have he : deriv (fun t => Real.log (P.eval t)) =ᶠ[𝓝 x]
      (fun t => P.derivative.eval t / P.eval t) :=
    hn.mono (fun t ht => ((P.hasDerivAt t).log ht).deriv)
  rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
  have hd := (P.derivative.hasDerivAt x).div (P.hasDerivAt x) hx
  change HasDerivAt (fun t => P.derivative.eval t / P.eval t) _ x at hd
  simpa [pow_two] using hd.deriv

theorem log_poly_signed_second (P : Polynomial ℝ) (x c : ℝ) (hx : P.eval x ≠ 0) (hc : c≠0) :
    iteratedDeriv 2 (fun t => Real.log (c*P.eval t)) x =
      (P.derivative.derivative.eval x * P.eval x - (P.derivative.eval x)^2)/(P.eval x)^2 := by
  have h := log_poly_second (C c*P) x (by simp [hx,hc])
  simp [Polynomial.derivative_mul] at h
  rw [h]
  field_simp

theorem witness_log_pos :
    0 < iteratedDeriv 2 (fun x => Real.log ((-1:ℝ)*(thetaPoly 3 31).eval x)) (-1/12:ℝ) := by
  obtain ⟨hneg,hpos⟩ := witness_real_jet
  rw [log_poly_signed_second _ _ _ hneg.ne (by norm_num)]
  apply div_pos
  · linarith
  · exact sq_pos_of_ne_zero hneg.ne

end ChromaticLog
