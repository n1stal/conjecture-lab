module
public import Result
public import OrdinaryFacet
@[expose] public section
namespace BellOrdinary
open HLSmells
noncomputable section
theorem projDet (a b:HLSmells.I→HLSmells.O):
    projE (deterministic a b)=project a b:=by
  funext e
  change HLSmells.eqProb (deterministic a b) e.1 e.2=HLSmells.det a b e.1 e.2
  rw [eqprob_det]
/-- The equality polytope in the original question is exactly the linear
projection of the full ordinary Bell local convex hull, not an approximation. -/
theorem projection_exact:projE '' fullLocal=equalityLocal:=by
  unfold fullLocal equalityLocal
  rw [LinearMap.image_convexHull]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨a,b,rfl⟩,rfl⟩
    exact ⟨a,b,projDet a b⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨deterministic a b,⟨a,b,rfl⟩,projDet a b⟩
theorem projection_face:projE '' fullFace=face:=by
  ext z
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨projection_exact ▸ Set.mem_image_of_mem projE h.1,h.2⟩
  · intro h
    have hm:z∈projE '' fullLocal:=projection_exact.symm ▸ h.1
    rcases hm with ⟨p,hp,rfl⟩
    exact ⟨p,⟨hp,h.2⟩,rfl⟩
/-- The same outcome-equality inequality is simultaneously a facet before and after projection;
its quantum, NS, and signalling optima all equal six while the local optimum is five. -/
theorem both_facet_exact_bounds:
    projE '' fullLocal=equalityLocal ∧ projE '' fullFace=face ∧
    Module.finrank ℝ (vectorSpan ℝ fullLocal)=960 ∧
    Module.finrank ℝ (vectorSpan ℝ fullFace)=959 ∧
    Module.finrank ℝ (vectorSpan ℝ equalityLocal)=100 ∧
    Module.finrank ℝ (vectorSpan ℝ face)=99 ∧
    IsGreatest (sc '' equalityLocal) 5 ∧
    complexProjective4 pstar ∧ noSignalling pstar ∧ score (eqProb pstar)=6 ∧
    IsGreatest (scores {p|finiteQuantum p}) 6 ∧
    IsGreatest (scores {p|noSignalling p}) 6 ∧ IsGreatest (scores {p|normalized p}) 6 ∧
    (∀ P:Set Behavior, pstar∈P→(∀p∈P,normalized p)→IsGreatest (scores P) 6):=by
  exact ⟨projection_exact,projection_face,full_probability_facet.1,
    full_probability_facet.2,outcome_equality_facet_counterexample⟩
#print axioms both_facet_exact_bounds
end
end BellOrdinary
