module
public import OrdinaryBounds
public import BellCertificate
@[expose] public section
namespace BellOrdinary
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
def witnessTable (i:W) : Beh := deterministic (asgA i.val) (asgB i.val)
theorem witness_face (i:W) : witnessTable i ∈ fullFace := by
  refine ⟨det_local _ _,?_⟩
  change scFull (deterministic (asgA i.val) (asgB i.val))=5
  rw [scFull_eval,eqprob_det,HLSmells.score_det,lossOK];norm_num
theorem witness960 : LinearIndependent ℝ witnessTable := witness_indep unitOK
theorem face_lower : 959 ≤ Module.finrank ℝ (vectorSpan ℝ fullFace) := by
  have h := witness960.affineIndependent.finrank_vectorSpan (n:=959) (by simp [W])
  have sub: Set.range witnessTable ⊆ fullFace := by rintro _ ⟨i,rfl⟩; exact witness_face i
  have m := Submodule.finrank_mono (vectorSpan_mono ℝ sub)
  rw [h] at m
  exact m
theorem properSpan : vectorSpan ℝ fullFace < vectorSpan ℝ fullLocal := by
  refine lt_of_le_of_ne (vectorSpan_mono ℝ (fun _ hp=>hp.1)) ?_
  intro heq
  let bad := deterministic (fun _=>0) (fun _=>0)
  have badscore : scFull bad = -30 := by
    unfold bad
    rw [scFull_eval,eqprob_det,HLSmells.score_det,show HLSmells.loss (fun _=>0) (fun _=>0)=36 by decide +kernel]
    norm_num
  have hm:=vsub_mem_vectorSpan ℝ (det_local (fun _=>0) (fun _=>0)) (witness_face 0).1
  change bad - witnessTable 0 ∈ vectorSpan ℝ fullLocal at hm
  rw [← heq] at hm
  have hz:=span_face_ker hm
  change scFull (bad - witnessTable 0)=0 at hz
  rw [map_sub,badscore,(witness_face 0).2] at hz
  norm_num at hz
/-- The full (unprojected) ordinary (10,10,4,4) local Bell polytope has affine dimension
960. Its exposed score-five face has affine dimension 959, so it is a facet. -/
theorem full_probability_facet :
    Module.finrank ℝ (vectorSpan ℝ fullLocal) = 960 ∧
    Module.finrank ℝ (vectorSpan ℝ fullFace) = 959 := by
  have h₁ : Module.finrank ℝ (vectorSpan ℝ fullFace) <
      Module.finrank ℝ (vectorSpan ℝ fullLocal) := Submodule.finrank_lt_finrank_of_lt properSpan
  have h₂:=face_lower
  have h₃:=local_at_most
  omega
#print axioms witness960
#print axioms full_probability_facet
#print axioms all_valid
end
end BellOrdinary
