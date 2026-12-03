module
public import PublicModel
public import FullResult
@[expose] public section
namespace OutcomeEquality
open scoped BigOperators
noncomputable section
/-- In (2,10,4), one and the same outcome-equality functional is a bona fide facet
both before and after projection, yet its attained local, quantum, no-signalling
and signalling maxima are 5, 6, 6, 6. The signed functional, measured coordinates,
full convex hull, Hilbert space, observables and Born rule are specified above. -/
theorem fhzg_strict_gap_counterexample:resultStatement := by
  unfold resultStatement
  have pv (z:E):value z=HLSmells.sc z:=by
    rw [HLSmells.sc_eval];rfl
  have scs (p:Table):valP p=HLSmells.score (HLSmells.eqProb p):=rfl
  have el:eqLocal=HLSmells.equalityLocal:=BellOrdinary.projection_exact
  have ef:eface=HLSmells.face:=by
    ext z
    change (z∈eqLocal ∧ value z=5) ↔ z∈HLSmells.equalityLocal ∧ HLSmells.sc z=5
    rw [el,pv]
  have ff:fface=BellOrdinary.fullFace:=by
    ext p
    change (p∈fullPoly ∧ valP p=5) ↔ p∈BellOrdinary.fullLocal ∧ BellOrdinary.scFull p=5
    rw [scs,BellOrdinary.scFull_eval]; rfl
  refine ⟨BellOrdinary.full_probability_facet.1,ff ▸ BellOrdinary.full_probability_facet.2,
    el ▸ HLSmells.local_dim,ef ▸ HLSmells.facet_dim,?_,?_,?_,?_,?_,?_⟩
  · rw [ff,ef]
    exact BellOrdinary.projection_face
  · rw [el,show value=HLSmells.sc.toFun from funext pv]
    exact HLSmells.local_max
  · exact HLSmells.model_max _ HLSmells.pstar_finite_quantum (fun _ h=>h.1)
  · exact HLSmells.model_max _ HLSmells.pstar_NS (fun _ h=>h.1)
  · exact HLSmells.model_max _ HLSmells.pstar_NS.1 (fun _ h=>h)
  · rcases HLSmells.pstar_quantum with ⟨psi,A,B,h1,h2,h3,h4⟩
    refine ⟨HLSmells.pstar,⟨psi,A,B,(fun _ c=>c),(fun _ d=>d),h1,h2,h3,?_⟩,HLSmells.pstar_NS,HLSmells.pstar_score⟩
    intro i j c d
    rw [h4];unfold HLSmells.cborn;symm
    rw [Finset.sum_eq_single c]
    · simp
    · intro a _ hne;simp [hne]
    · simp
#print axioms fhzg_strict_gap_counterexample
end
end OutcomeEquality
