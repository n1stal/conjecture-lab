module
public import KLRInverseBound
public import KLRFiberArea
public import KLRUpper

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset MeasureTheory
open scoped BigOperators Classical
set_option maxHeartbeats 500000

/-- Actual sublevel area lower bound, uniform in both degree and level
throughout the open subunit regime. The constant is absolute. -/
theorem klr_uniform_quadratic_lower {n:ℕ}{a:Fin n→ℂ}{t:ℝ}
    (hn:0<n)(ht0:0<t)(ht1:t<1)(ha:∀i,‖a i‖≤1):
    Real.pi*t^2/(16777216*(n:ℝ))≤evalLemArea (rootPolynomial a) t := by
  by_cases hroot:∃i,‖a i‖≤klrScale a t/20
  · exact klr_deep_lower hn ht0 ht1.le ha hroot
  push Not at hroot
  by_cases hvalue:∃z:ℂ,‖z‖≤klrScale a t/40 ∧ ‖(rootPolynomial a).eval z‖≤t/2
  · obtain ⟨z,hz,hv⟩:=hvalue
    exact klr_deep_value_lower hn ht0 ht1.le ha hroot hz hv
  push Not at hvalue
  let L:ℝ:=1/(3600*(n:ℝ))
  have hdeg:0<(rootPolynomial a).natDegree:=by simpa using hn
  have hfin:volume (evalLemSet (rootPolynomial a) (t/2))≠⊤:=
    evalLemSet_disk_finite ha (by linarith)
  have hmass:=fiber_area_lower_constant (rootPolynomial a) hdeg
    (s:=t/2) (L:=L) (by positivity) (by positivity)
    (fun w hw hreg=>klr_inverse_mass hn ht0 ht1.le ha hvalue hw hreg) hfin
  have hbound:Real.pi*t^2/(16777216*(n:ℝ))≤L*Real.pi*(t/2)^2/512:=by
    dsimp[L]
    have hN:(0:ℝ)<n:=by exact_mod_cast hn
    have he:1/(3600*(n:ℝ))*Real.pi*(t/2)^2/512=
       Real.pi*t^2/(7372800*(n:ℝ)):=by ring
    rw [he]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  exact hbound.trans (hmass.trans
    (evalLemArea_mono (show t/2≤t by linarith) (evalLemSet_disk_finite ha ht1.le)))

/-- The fixed-subunit-level sharp order posed by Krishnapur, Lundberg and
Ramachandran (2025, section 6.3). The lower bound is for every actual monic
polynomial with all indicated roots in the closed unit disk; the upper
bound uses actual unit-circle roots, not a relaxation. -/
theorem klr_fixed_subunit_sharp {t:ℝ}(ht0:0<t)(ht1:t<1):
    ∃ c C:ℝ,0<c ∧ 0<C ∧ ∀ n:ℕ,0<n→
      (∀a:Fin n→ℂ,(∀i,‖a i‖≤1)→
        c/(n:ℝ)≤evalLemArea (rootPolynomial a) t) ∧
      (∃a:Fin n→ℂ,(∀i,‖a i‖=1) ∧
        evalLemArea (rootPolynomial a) t≤C/(n:ℝ)) := by
  obtain ⟨C,hC,hupper⟩:=klr_upper_subunit ht0 ht1
  refine ⟨Real.pi*t^2/16777216,C,by positivity,hC,?_⟩
  intro n hn
  refine ⟨?_,hupper n hn⟩
  intro a ha
  rw [div_div]
  exact klr_uniform_quadratic_lower hn ht0 ht1 ha

#print axioms klr_uniform_quadratic_lower
#print axioms klr_fixed_subunit_sharp
end KLR2025
