module
public import F12CompositeEmbedding
public import F12PalomarDefinitions
@[expose] public section
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace HybridGPT

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

-- Explicit bridges assert literal definitional equality of the displayed
-- proof-free Challenge model and the canonical checked physical model.
theorem statement_local : Statement.localStates=omegaL := rfl
theorem statement_joint : Statement.jointStates=joint := rfl
theorem statement_localGen : Statement.localGen=lGen := rfl
theorem statement_jointGen : Statement.jointGen=bGen := rfl
theorem statement_cone : Statement.localCone=localCone := rfl
theorem statement_separable : Statement.separable=separable := rfl
-- Make the sum bridge polymorphic so elaboration need not reduce the
-- concrete 400-element Fintype while comparing two coordinate definitions.
theorem statement_tensor {ι κ:Type*} (a:Vec ι) (b:Vec κ) :
    Statement.tensor a b=tensor a b := rfl
theorem statement_score_general {ι:Type*}[Fintype ι] (e x:Vec ι) :
    Statement.score e x=dotL e x := by
  rw [Statement.score,dotL_apply]
theorem statement_score (e x:L) : Statement.score e x=dotL e x :=
  statement_score_general e x
theorem statement_prod (e f:L) (x:AB) : Statement.productScore e f x=prodEval e f x := by
  unfold Statement.productScore prodEval
  rw [statement_tensor,statement_score_general]
theorem statement_map (A B:L→ₗ[ℝ]L) (x:AB) :
    Statement.productMove A B x=tenMap A B x := by
  funext ij
  simp only [Statement.productMove,tenMap,LinearMap.coe_mk,AddHom.coe_mk]
theorem statement_swap (x:AB) : Statement.swapMove x=swapAB x := rfl
theorem statement_conditionB (e:L) (x:AB) : Statement.conditionB e x=condB e x := rfl
theorem statement_conditionA (e:L) (x:AB) : Statement.conditionA e x=condA e x := rfl
theorem statement_effect (e:L) : Statement.effect Statement.localStates e=Effect e := by
  unfold Statement.effect Effect
  rw [statement_local]
  simp only [statement_score_general]
theorem statement_joint_effect (e:AB) :
    Statement.effect Statement.jointStates e=JointEffect e := by
  unfold Statement.effect JointEffect
  rw [statement_joint]
  simp only [statement_score_general]

theorem statement_state_geometry : Statement.stateGeometry := by
  let h := irreducible_nonquantum_reversible_entanglement
  unfold Statement.stateGeometry Statement.coneIrreducible
  exact ⟨h.localCompact,h.jointCompact,h.localConvex,h.jointConvex,
    h.localNonempty,h.jointNonempty,h.localNormalized,h.jointNormalized,
    h.localFullSpan,h.jointFullSpan,h.localDimension,h.jointDimension,
    h.conePointed,h.coneAdd,h.coneScale,h.coneIrreducible,h.actualPure⟩

theorem statement_composition_geometry : Statement.compositionGeometry := by
  let h := irreducible_nonquantum_reversible_entanglement
  unfold Statement.compositionGeometry
  refine ⟨?_,h.productStates,h.productEffects,h.productEvaluation,h.tomography,
    h.conditionalB,h.conditionalA⟩
  intro f hf
  obtain ⟨e,he,heq⟩ := h.fullLocalEffects f hf
  refine ⟨e,he,?_⟩
  intro x
  exact congrArg (fun m:L→ₗ[ℝ]ℝ=>m x) heq

theorem statement_dynamics_geometry : Statement.dynamicsGeometry := by
  let h := irreducible_nonquantum_reversible_entanglement
  let localGroup : Set (L→ₗ[ℝ]L) := {T | AllowedLocal T}
  let jointGroup : Set (AB→ₗ[ℝ]AB) := {T | AllowedJoint T}
  refine ⟨localGroup,jointGroup,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨h.localIdentity,h.localCompose,h.localInverse,h.localPreserve⟩
  · refine ⟨h.jointIdentity,h.jointCompose,h.jointInverse,?_⟩
    intro T hT x hx
    exact hT.1 x hx
  · change IsConnected localActionCoeffs
    exact h.localGroupConnected
  · change IsCompact localActionCoeffs
    exact h.localGroupCompact
  · exact h.transitive
  · intro A B ha hb
    exact ⟨tenMap A B,h.productDynamics A B ha hb,fun x=>rfl⟩
  · refine ⟨entangleMap,h.entangling.1,init,h.entangling.2.1,?_,?_,?_⟩
    · change entangleMap (tensor init init)∈joint
      rw [entangle_maps]
      exact entangled_joint
    · change entangleMap (tensor init init)∉separable
      rw [entangle_maps]
      exact entangled_not_separable
    · intro A B
      refine ⟨?_,?_,?_⟩
      · intro heq
        exact h.notProduct A B (LinearMap.ext fun x=>heq x)
      · intro heq
        exact (h.notSwapProduct A B).1 (LinearMap.ext fun x=>heq x)
      · intro heq
        exact (h.notSwapProduct A B).2 (LinearMap.ext fun x=>heq x)

theorem statement_local_noembed (d:ℕ) :
    ¬Statement.hasQuantumEmbedding Statement.localStates d := by
  rintro ⟨ρ,E,hp,ht,hm,he,hec,hprob⟩
  apply (no_quantum_embedding (n:=Fin d))
  refine ⟨⟨ρ,E,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa only [statement_local] using hp
  · simpa only [statement_local] using ht
  · simpa only [statement_local] using hm
  · simpa only [statement_effect] using he
  · simpa only [statement_effect] using hec
  · simp only [statement_effect,statement_score_general] at hprob
    simpa only [statement_local] using hprob

theorem statement_joint_noembed (d:ℕ) :
    ¬Statement.hasQuantumEmbedding Statement.jointStates d := by
  rintro ⟨ρ,E,hp,ht,hm,he,hec,hprob⟩
  apply no_joint_quantum_embedding (Fin d)
  refine ⟨⟨ρ,E,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa only [statement_joint] using hp
  · simpa only [statement_joint] using ht
  · simpa only [statement_joint] using hm
  · simpa only [statement_joint_effect] using he
  · simpa only [statement_joint_effect] using hec
  · simp only [statement_joint_effect,statement_score_general] at hprob
    simpa only [statement_joint] using hprob

/-- Same independently defined theorem as the Challenge. Its model uses the
full literal tensor coordinate state sets, unrestricted effects, actual
reversible groups and finite complex matrix embeddings, without any proof
constants shared by importing the Challenge. -/
theorem palomar_main_result : Statement.literalF12Counterexample :=
  ⟨statement_state_geometry,statement_composition_geometry,statement_dynamics_geometry,
    statement_local_noembed,statement_joint_noembed⟩

#print axioms palomar_main_result
end HybridGPT
