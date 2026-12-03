module
public import F12Cone
public import F12Completeness
public import F12Entangle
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
set_option maxHeartbeats 4000000

theorem local_full_span : Submodule.span ℝ omegaL=⊤ := by
  have h:=Submodule.span_mono (R:=ℝ) (subset_convexHull ℝ lGen)
  rw [lGen_span] at h
  exact top_unique h
theorem joint_full_span : Submodule.span ℝ joint=⊤ := by
  have h:=Submodule.span_mono (R:=ℝ) (subset_convexHull ℝ bGen)
  rw [bGen_span] at h
  exact top_unique h

theorem local_nonempty : omegaL.Nonempty :=
  ⟨init,subset_convexHull ℝ _ init_gen⟩
theorem joint_nonempty : joint.Nonempty := ⟨entangled,entangled_joint⟩

theorem unrestricted_effect (f:L→ₗ[ℝ]ℝ)
    (h:∀x∈omegaL,0≤f x ∧ f x≤1) :
    ∃ e:L,Effect e ∧ f=dotL e := by
  refine ⟨fun i=>f (Pi.single i 1),?_,linear_eq_dot f⟩
  intro x hx
  rw [←linear_eq_dot f]
  exact h x hx

theorem joint_group_id : AllowedJoint LinearMap.id :=
  ⟨fun _ hx=>hx,LinearMap.id,fun _ hx=>hx,by simp,by simp⟩
theorem joint_group_comp {S T:AB→ₗ[ℝ]AB} (hS:AllowedJoint S) (hT:AllowedJoint T) :
    AllowedJoint (S.comp T) := by
  obtain ⟨hSp,Si,hSip,hSiS,hSSi⟩:=hS
  obtain ⟨hTp,Ti,hTip,hTiT,hTTi⟩:=hT
  refine ⟨fun x hx=>hSp _ (hTp _ hx),Ti.comp Si,
    fun x hx=>hTip _ (hSip _ hx),?_,?_⟩
  · apply LinearMap.ext; intro x
    change Ti (Si (S (T x)))=x
    have h1 : Si (S (T x))=T x := LinearMap.ext_iff.mp hSiS (T x)
    have h2 : Ti (T x)=x := LinearMap.ext_iff.mp hTiT x
    rw [h1,h2]
  · apply LinearMap.ext; intro x
    change S (T (Ti (Si x)))=x
    have h1 : T (Ti (Si x))=Si x := LinearMap.ext_iff.mp hTTi (Si x)
    have h2 : S (Si x)=x := LinearMap.ext_iff.mp hSSi x
    rw [h1,h2]
theorem joint_group_inv {T:AB→ₗ[ℝ]AB} (hT:AllowedJoint T) :
    ∃S:AB→ₗ[ℝ]AB,AllowedJoint S ∧ S.comp T=LinearMap.id ∧ T.comp S=LinearMap.id := by
  obtain ⟨hTp,S,hSp,hST,hTS⟩:=hT
  exact ⟨S,⟨hSp,T,hTp,hTS,hST⟩,hST,hTS⟩

/-- Literal strengthened F12 hypothesis and negated embedding conclusion for
the displayed hybrid. No numerical search, no restricted effect proxy.
The product coordinate space has dimension 400, local dimension 20. -/
structure F12Counterexample : Prop where
  localCompact : IsCompact omegaL
  jointCompact : IsCompact joint
  localConvex : Convex ℝ omegaL
  jointConvex : Convex ℝ joint
  localNonempty : omegaL.Nonempty
  jointNonempty : joint.Nonempty
  localNormalized : ∀x∈omegaL,normL x=1
  jointNormalized : ∀x∈joint,normAB x=1
  localFullSpan : Submodule.span ℝ omegaL=⊤
  jointFullSpan : Submodule.span ℝ joint=⊤
  localDimension : Module.finrank ℝ L=20
  jointDimension : Module.finrank ℝ AB=400
  conePointed : ∀x:L,x∈localCone→-x∈localCone→x=0
  coneAdd : ∀x y:L,x∈localCone→y∈localCone→x+y∈localCone
  coneScale : ∀ r : ℝ, 0 ≤ r → ∀ x : L, x ∈ localCone → (r • x) ∈ localCone
  coneIrreducible : ∀(C D:Set L)(U V:Submodule ℝ L),Disjoint U V→
    (∀x∈C,x∈localCone ∧ x∈U)→(∀x∈D,x∈localCone ∧ x∈V)→
    (∃x∈C,x≠0)→(∃x∈D,x≠0)→¬(∀x∈localCone,∃y∈C,∃z∈D,x=y+z)
  actualPure : omegaL.extremePoints ℝ=lGen
  fullLocalEffects : ∀f:L→ₗ[ℝ]ℝ,(∀x∈omegaL,0≤f x ∧ f x≤1)→
    ∃e:L,Effect e ∧ f=dotL e
  localIdentity : AllowedLocal LinearMap.id
  localCompose : ∀S T:L→ₗ[ℝ]L,AllowedLocal S→AllowedLocal T→AllowedLocal (S.comp T)
  localInverse : ∀T:L→ₗ[ℝ]L,AllowedLocal T→
    ∃S:L→ₗ[ℝ]L,AllowedLocal S ∧ S.comp T=LinearMap.id ∧ T.comp S=LinearMap.id
  localPreserve : ∀T:L→ₗ[ℝ]L,AllowedLocal T→∀x∈omegaL,T x∈omegaL
  localGroupConnected : IsConnected localActionCoeffs
  localGroupCompact : IsCompact localActionCoeffs
  transitive : ∀a b:L,a∈omegaL.extremePoints ℝ→b∈omegaL.extremePoints ℝ→
    ∃T:L→ₗ[ℝ]L,AllowedLocal T ∧ T a=b
  jointIdentity : AllowedJoint LinearMap.id
  jointCompose : ∀S T:AB→ₗ[ℝ]AB,AllowedJoint S→AllowedJoint T→AllowedJoint (S.comp T)
  jointInverse : ∀T:AB→ₗ[ℝ]AB,AllowedJoint T→
    ∃S:AB→ₗ[ℝ]AB,AllowedJoint S ∧ S.comp T=LinearMap.id ∧ T.comp S=LinearMap.id
  productStates : ∀a b:L,a∈omegaL→b∈omegaL→tensor a b∈joint
  productEffects : ∀e f:L,Effect e→Effect f→∀x∈joint,
    0≤prodEval e f x ∧ prodEval e f x≤1
  productEvaluation : ∀e f a b:L,prodEval e f (tensor a b)=dotL e a*dotL f b
  tomography : ∀x y:AB,(∀e f:L,Effect e→Effect f→prodEval e f x=prodEval e f y)→x=y
  productDynamics : ∀S T:L→ₗ[ℝ]L,AllowedLocal S→AllowedLocal T→AllowedJoint (tenMap S T)
  conditionalB : ∀e:L,Effect e→∀x∈joint,0<prodEval e unitE x→
    (((1/prodEval e unitE x):ℝ) • condB e x) ∈ omegaL
  conditionalA : ∀f:L,Effect f→∀x∈joint,0<prodEval unitE f x→
    (((1/prodEval unitE f x):ℝ) • condA f x) ∈ omegaL
  entangling : AllowedJoint entangleMap ∧ init∈omegaL.extremePoints ℝ ∧
    entangleMap (tensor init init)=entangled ∧ entangled∈joint ∧ entangled∉separable
  notProduct : ∀A B:L→ₗ[ℝ]L,entangleMap≠tenMap A B
  notSwapProduct : ∀A B:L→ₗ[ℝ]L,entangleMap≠(tenMap A B).comp swapAB ∧
    entangleMap≠swapAB.comp (tenMap A B)
  noEmbedding : ∀d:ℕ,¬Nonempty (QuantumEmbedding (Fin d))

theorem irreducible_nonquantum_reversible_entanglement : F12Counterexample where
  localCompact:=local_compact
  jointCompact:=joint_compact
  localConvex:=convex_convexHull ℝ lGen
  jointConvex:=convex_convexHull ℝ bGen
  localNonempty:=local_nonempty
  jointNonempty:=joint_nonempty
  localNormalized:=fun _ hx=>local_norm hx
  jointNormalized:=fun _ hx=>joint_norm hx
  localFullSpan:=local_full_span
  jointFullSpan:=joint_full_span
  localDimension:=by simp [L,LI,P,D,Vec]
  jointDimension:=by simp [AB,BI,L,LI,P,D,Vec]
  conePointed:=fun _ hx hy=>localCone_pointed hx hy
  coneAdd:=fun _ _ hx hy=>localCone_add hx hy
  coneScale:=fun _ hr _ hx=>localCone_smul hr hx
  coneIrreducible:=no_cone_split
  actualPure:=local_pure
  fullLocalEffects:=unrestricted_effect
  localIdentity:=allowed_id
  localCompose:=fun _ _ hs ht=>allowed_comp hs ht
  localInverse:=fun _ h=>allowed_inv h
  localPreserve:=fun _ h=>allowed_preserves h
  localGroupConnected:=local_group_isConnected
  localGroupCompact:=local_group_compact
  transitive:=fun _ _ ha hb=>local_transitive ha hb
  jointIdentity:=joint_group_id
  jointCompose:=fun _ _ hs ht=>joint_group_comp hs ht
  jointInverse:=fun _ ht=>joint_group_inv ht
  productStates:=fun _ _ ha hb=>local_products ha hb
  productEffects:=fun _ _ he hf _ hx=>product_probability he hf hx
  productEvaluation:=prodEval_on_product
  tomography:=local_tomography
  productDynamics:=fun _ _ hs ht=>allowed_product_move hs ht
  conditionalB:=fun _ he _ hx hp=>condB_state he hx hp
  conditionalA:=fun _ hf _ hx hp=>condA_state hf hx hp
  entangling:=⟨entangle_allowed,init_pure,entangle_maps,entangled_joint,entangled_not_separable⟩
  notProduct:=entangle_not_product
  notSwapProduct:=entangle_not_swap_product
  noEmbedding:=fun _=>no_quantum_embedding

#print axioms irreducible_nonquantum_reversible_entanglement
end HybridGPT
