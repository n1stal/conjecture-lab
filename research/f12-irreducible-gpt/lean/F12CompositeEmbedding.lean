module
public import F12Solution
@[expose] public section
noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix
namespace HybridGPT

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000

def JointEffect (e:AB) : Prop := ∀x∈joint,0≤dotL e x ∧ dotL e x≤1

/-- Even an affine embedding of the composite alone, with arbitrary quantum
effects for its full unrestricted order-unit interval, is impossible. This
does not presuppose quantum embeddings of its local systems. -/
structure JointQuantumEmbedding (n:Type*) [Fintype n] [DecidableEq n] where
  state : AB→Op n
  effect : AB→Op n
  state_pos : ∀x∈joint,(state x).PosSemidef
  state_trace : ∀x∈joint,Matrix.trace (state x)=1
  midpoint : ∀x y:AB,x∈joint→y∈joint→
    state ((1/2:ℝ) • x+(1/2:ℝ) • y) =
      (1/2:ℝ) • state x+(1/2:ℝ) • state y
  effect_pos : ∀e:AB,JointEffect e→(effect e).PosSemidef
  effect_compl_pos : ∀e:AB,JointEffect e→(1-effect e).PosSemidef
  probability : ∀e x:AB,JointEffect e→x∈joint→
    (Matrix.trace (effect e*state x)).re=dotL e x

theorem lift_joint_effect {e:L} (he:Effect e) : JointEffect (tensor e unitE) :=
  fun x hx=>product_probability he unitE_effect hx

theorem no_joint_quantum_embedding (n:Type*) [Fintype n] [DecidableEq n] :
    ¬Nonempty (JointQuantumEmbedding n) := by
  rintro ⟨M⟩
  have hi : init∈omegaL:=subset_convexHull ℝ _ init_gen
  apply (no_quantum_embedding (n:=n))
  refine ⟨{ state := fun x=>M.state (tensor x init),
            effect := fun e=>M.effect (tensor e unitE),
            state_pos := fun x hx=>M.state_pos _ (local_products hx hi),
            state_trace := fun x hx=>M.state_trace _ (local_products hx hi),
            midpoint := ?_,
            effect_pos := fun _ he=>M.effect_pos _ (lift_joint_effect he),
            effect_compl_pos := fun _ he=>M.effect_compl_pos _ (lift_joint_effect he),
            probability := ?_ }⟩
  · intro x y hx hy
    have hh : tensor ((1/2:ℝ) • x+(1/2:ℝ) • y) init =
        (1/2:ℝ) • tensor x init+(1/2:ℝ) • tensor y init := by
      change tensorR init ((1/2:ℝ) • x+(1/2:ℝ) • y)=_
      rw [map_add,map_smul,map_smul]
      rfl
    rw [hh]
    exact M.midpoint _ _ (local_products hx hi) (local_products hy hi)
  · intro e x he hx
    rw [M.probability _ _ (lift_joint_effect he) (local_products hx hi)]
    change prodEval e unitE (tensor x init)=dotL e x
    rw [prodEval_on_product,unitE_eval,local_norm hi,mul_one]

/-- The complete original strengthened F12 counterexample and the stronger
independent composite-only nonembedding conclusion. -/
theorem irreducible_nonquantum_even_composite_embedding :
    F12Counterexample ∧ (∀d:ℕ,¬Nonempty (JointQuantumEmbedding (Fin d))) :=
  ⟨irreducible_nonquantum_reversible_entanglement,fun d=>no_joint_quantum_embedding (Fin d)⟩

#print axioms no_joint_quantum_embedding
#print axioms irreducible_nonquantum_even_composite_embedding
end HybridGPT
