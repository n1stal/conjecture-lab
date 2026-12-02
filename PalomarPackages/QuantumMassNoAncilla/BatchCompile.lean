module
public import QuantumGate
public import TensorFactor
@[expose] public section
open scoped BigOperators
set_option linter.unusedSimpArgs false
namespace QuantumGate
noncomputable section

def localList {r n : ℕ} (i : Fin n) (U : Bool → Bool → ℂ) (js : List (Fin r)) :
    List (Gate (Fin r × Fin n)) := js.map (fun j => .one (j,i) U)

theorem localList_eval {r n : ℕ} (i : Fin n) (U : Bool → Bool → ℂ) (js : List (Fin r))
    (p : StateFactor.BatchState r n) : eval (localList i U js) p = StateFactor.localCopies i U js p := by
  induction js generalizing p with
  | nil => rfl
  | cons j js ih => exact ih (StateFactor.batchOne j i U p)

theorem localList_valid {r n : ℕ} (i : Fin n) (U : Bool → Bool → ℂ) (js : List (Fin r))
    (h : (StateFactor.Op.one i U).valid) :
    ∀ g ∈ localList i U js, g.valid := by
  intro g hg
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
  exact h

theorem localList_cost {r n : ℕ} (i : Fin n) (U : Bool → Bool → ℂ) (js : List (Fin r)) :
    cost (localList i U js) = 0 := by
  simp [cost, localList, List.map_map, Function.comp_def, Gate.cost]

theorem clean_localCopies {r n : ℕ} {A : Type*} [DecidableEq A]
    (i : Fin n) (U : Bool → Bool → ℂ) (js : List (Fin r))
    (h : (StateFactor.Op.one i U).valid) :
    ∃ gs : List (Gate ((Fin r × Fin n) ⊕ A)), (∀ g ∈ gs, g.valid) ∧
       cost gs = 0 ∧ CleanImplements gs (StateFactor.localCopies i U js) := by
  refine ⟨(localList i U js).map (Gate.map Function.Embedding.inl), ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
    exact Gate.map_valid _ _ (localList_valid i U js h g' hg')
  · rw [map_cost, localList_cost]
  · intro p
    rw [map_left_eval, localList_eval]

abbrev DiagonalBound (r n B : ℕ) (A : Type*) [DecidableEq A] :=
    ∀ f : StateFactor.Bits n → ℂ, (∀ x, Complex.normSq (f x) = 1) →
      ∃ gs : List (Gate ((Fin r × Fin n) ⊕ A)), (∀ g ∈ gs, g.valid) ∧
        cost gs ≤ B ∧ CleanImplements gs (StateFactor.batchDiag f)

theorem compile_op {r n B : ℕ} {A : Type*} [DecidableEq A]
    (hDiag : DiagonalBound r n B A) (op : StateFactor.Op n) (h : op.valid) :
    ∃ gs : List (Gate ((Fin r × Fin n) ⊕ A)), (∀ g ∈ gs, g.valid) ∧
      cost gs ≤ op.nDiag * B ∧ CleanImplements gs (StateFactor.evalBatchOp (r:=r) op) := by
  cases op with
  | diag f =>
    change ∃ gs : List (Gate ((Fin r × Fin n) ⊕ A)), (∀ g ∈ gs, g.valid) ∧ cost gs ≤ 1 * B ∧ CleanImplements gs (StateFactor.batchDiag f)
    simpa using hDiag f h
  | one i U =>
    obtain ⟨gs,hv,hcost,himpl⟩ := clean_localCopies (A:=A) i U (List.ofFn (fun j : Fin r => j)) h
    exact ⟨gs,hv,by simp [hcost, StateFactor.Op.nDiag],himpl⟩

theorem compile_ops {r n B : ℕ} {A : Type*} [DecidableEq A]
    (hDiag : DiagonalBound r n B A) (ops : List (StateFactor.Op n))
    (h : ∀ op ∈ ops, op.valid) :
    ∃ gs : List (Gate ((Fin r × Fin n) ⊕ A)), (∀ g ∈ gs, g.valid) ∧
      cost gs ≤ (ops.map StateFactor.Op.nDiag).sum * B ∧
      CleanImplements gs (StateFactor.evalBatch (r:=r) ops) := by
  induction ops with
  | nil => exact ⟨[],by simp,by simp [cost],fun _ => rfl⟩
  | cons op ops ih =>
    obtain ⟨gs,hv,hcost,himpl⟩ := compile_op hDiag op (h _ (by simp))
    obtain ⟨hs,hv',hcost',himpl'⟩ := ih (fun op' hop' => h _ (by simp [hop']))
    refine ⟨gs ++ hs, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hv _ hg
      · exact hv' _ hg
    · rw [cost_append, List.map_cons, List.sum_cons, Nat.add_mul]
      omega
    · exact clean_append himpl himpl'

theorem compile_normalized_batch {r n B : ℕ} {A : Type*} [DecidableEq A]
    (hDiag : DiagonalBound r n B A)
    (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ∃ gs : List (Gate ((Fin r × Fin n) ⊕ A)), (∀ g ∈ gs, g.valid) ∧
      cost gs ≤ (n+1)*B ∧
      eval gs (embedClean (fun x : StateFactor.Batch r n => if x = fun _ => false then 1 else 0)) =
        embedClean (StateFactor.tensor (fun _ : Fin r => ψ)) := by
  classical
  obtain ⟨ops,hv,hl,hd,he⟩ := StateFactor.exact_batch_state_factorization r n ψ h
  obtain ⟨gs,hv',hc,hi⟩ := compile_ops hDiag ops hv
  exact ⟨gs,hv',hd ▸ hc, by rw [hi,he]⟩

#print axioms compile_normalized_batch
end
end QuantumGate
