module
public import FacetGeometry
public import QuantumUnrestricted
@[expose] public section
namespace HLSmells
open scoped BigOperators
noncomputable section
def scores (P:Set Behavior):Set ℝ:=(fun p=>score (eqProb p)) '' P
theorem local_max:IsGreatest (sc '' equalityLocal) 5:=by
  refine ⟨⟨zword witness,(inface witness witness_tight).1,(inface witness witness_tight).2⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact local_valid z hz
/-- By sandwiching, maximization over *any* models containing this ordinary
complex quantum strategy and consisting of legitimate probability distributions has
the same attained optimal score. In particular no quantum relaxation is used. -/
theorem model_max (P:Set Behavior) (hp:pstar∈P) (hr:∀p∈P,normalized p):
    IsGreatest (scores P) 6:=by
  refine ⟨⟨pstar,hp,pstar_score⟩,?_⟩
  rintro _ ⟨p,hpp,rfl⟩
  exact NS_upper _ (hr p hpp)
/-- Counterexample for the original (2,10,4) Bell-equality local facet.
The quantified sandwich covers unrestricted finite-dimensional quantum strategies as
well as normalized no-signalling and signalling correlations. -/
theorem outcome_equality_facet_counterexample:
  Module.finrank ℝ (vectorSpan ℝ equalityLocal)=100 ∧
  Module.finrank ℝ (vectorSpan ℝ face)=99 ∧
  IsGreatest (sc '' equalityLocal) 5 ∧
  complexProjective4 pstar ∧ noSignalling pstar ∧ score (eqProb pstar)=6 ∧
  IsGreatest (scores {p|finiteQuantum p}) 6 ∧
  IsGreatest (scores {p|noSignalling p}) 6 ∧ IsGreatest (scores {p|normalized p}) 6 ∧
  (∀P:Set Behavior, pstar∈P→(∀p∈P,normalized p)→IsGreatest (scores P) 6):=by
  exact ⟨local_dim,facet_dim,local_max,pstar_quantum,pstar_NS,pstar_score,
    model_max _ pstar_finite_quantum (fun _ h=>h.1),model_max _ pstar_NS (fun _ h=>h.1),model_max _ pstar_NS.1 (fun _ h=>h),
    model_max⟩
#print axioms outcome_equality_facet_counterexample
end
end HLSmells
