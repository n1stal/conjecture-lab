module
public import StateFactor
@[expose] public section
open scoped BigOperators
set_option linter.unusedSimpArgs false
namespace StateFactor
noncomputable section

abbrev Batch (r n : ℕ) := Fin r × Fin n → Bool
abbrev BatchState (r n : ℕ) := Batch r n → ℂ

def row {r n : ℕ} (x : Batch r n) (j : Fin r) : Bits n := fun i => x (j,i)

def tensor {r n : ℕ} (p : Fin r → State n) : BatchState r n :=
  fun x => ∏ j, p j (row x j)

def batchDiag {r n : ℕ} (f : Bits n → ℂ) (p : BatchState r n) : BatchState r n :=
  fun x => (∏ j, f (row x j)) * p x

def batchOne {r n : ℕ} (j : Fin r) (i : Fin n) (U : Bool → Bool → ℂ)
    (p : BatchState r n) : BatchState r n :=
  fun x => ∑ b : Bool, U (x (j,i)) b * p (Function.update x (j,i) b)

theorem batchDiag_tensor {r n : ℕ} (f : Bits n → ℂ) (p : Fin r → State n) :
    batchDiag f (tensor p) = tensor (fun j => (Op.diag f).eval (p j)) := by
  funext x
  simp [batchDiag, tensor, Op.eval, Finset.prod_mul_distrib]

theorem row_update_self {r n : ℕ} (x : Batch r n) (j : Fin r) (i : Fin n) (b : Bool) :
    row (Function.update x (j,i) b) j = Function.update (row x j) i b := by
  funext k
  by_cases h : k = i
  · subst k; simp [row]
  · simp [row, Function.update, h]

theorem row_update_other {r n : ℕ} (x : Batch r n) (j k : Fin r) (i : Fin n) (b : Bool)
    (h : k ≠ j) : row (Function.update x (j,i) b) k = row x k := by
  funext l
  simp [row, Function.update, h]

theorem batchOne_tensor {r n : ℕ} (j : Fin r) (i : Fin n) (U : Bool → Bool → ℂ)
    (p : Fin r → State n) :
    batchOne j i U (tensor p) = tensor (Function.update p j ((Op.one i U).eval (p j))) := by
  funext x
  unfold batchOne tensor
  have hj : j ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hj]
  have hrest : (∏ k ∈ Finset.univ.erase j, Function.update p j ((Op.one i U).eval (p j)) k (row x k)) =
      ∏ k ∈ Finset.univ.erase j, p k (row x k) := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [Function.update, Finset.ne_of_mem_erase hk]
  rw [hrest]
  simp only [Function.update_self, Op.eval, row]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← Finset.mul_prod_erase _ _ hj]
  rw [← mul_assoc]
  congr 1
  · congr 1
    exact congrArg (p j) (row_update_self x j i b)
  · apply Finset.prod_congr rfl
    intro k hk
    exact congrArg (p k) (row_update_other x j k i b (Finset.ne_of_mem_erase hk))

def localCopies {r n : ℕ} (i : Fin n) (U : Bool → Bool → ℂ) :
    List (Fin r) → BatchState r n → BatchState r n
  | [], p => p
  | j :: js, p => localCopies i U js (batchOne j i U p)

theorem localCopies_tensor {r n : ℕ} (i : Fin n) (U : Bool → Bool → ℂ)
    (js : List (Fin r)) (h : js.Nodup) (p : Fin r → State n) :
    localCopies i U js (tensor p) = tensor (fun j => if j ∈ js then (Op.one i U).eval (p j) else p j) := by
  induction js generalizing p with
  | nil => simp [localCopies]
  | cons k js ih =>
    rw [List.nodup_cons] at h
    rw [localCopies, batchOne_tensor, ih h.2]
    congr 1
    funext j
    by_cases e : j = k
    · subst j; simp [h.1]
    · simp [e, Function.update]

def evalBatchOp {r n : ℕ} (op : Op n) (p : BatchState r n) : BatchState r n :=
  match op with
  | .diag f => batchDiag f p
  | .one i U => localCopies i U (List.ofFn (fun j : Fin r => j)) p

theorem evalBatchOp_tensor {r n : ℕ} (op : Op n) (p : Fin r → State n) :
    evalBatchOp op (tensor p) = tensor (fun j => op.eval (p j)) := by
  cases op with
  | diag f => exact batchDiag_tensor f p
  | one i U =>
    change localCopies i U (List.ofFn (fun j : Fin r => j)) (tensor p) = _
    have h : (List.ofFn (fun j : Fin r => j)).Nodup := by
      exact List.nodup_ofFn.mpr Function.injective_id
    rw [localCopies_tensor i U _ h]
    congr 1
    funext j
    simp

def evalBatch {r n : ℕ} : List (Op n) → BatchState r n → BatchState r n
  | [], p => p
  | op :: ops, p => evalBatch ops (evalBatchOp op p)

theorem evalBatch_tensor {r n : ℕ} (ops : List (Op n)) (p : Fin r → State n) :
    evalBatch ops (tensor p) = tensor (fun j => eval ops (p j)) := by
  induction ops generalizing p with
  | nil => rfl
  | cons op ops ih =>
    rw [evalBatch, evalBatchOp_tensor, ih]
    rfl

theorem tensor_zeroState (r n : ℕ) :
    tensor (fun _ : Fin r => zeroState n) = fun x => if x = fun _ => false then 1 else 0 := by
  funext x
  by_cases hx : x = fun _ => false
  · subst x
    have hrow (j : Fin r) : row (fun _ : Fin r × Fin n => false) j = (fun _ => false) := rfl
    simp [tensor, zeroState, hrow]
  · have hh : ∃ j : Fin r, row x j ≠ fun _ => false := by
        by_contra! h
        apply hx
        funext a
        exact congrFun (h a.1) a.2
    obtain ⟨j,hj⟩ := hh
    simp only [tensor, zeroState, ite_eq_right hx]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_right hj, zero_mul]

theorem exact_batch_state_factorization (r n : ℕ) (ψ : State n)
    (h : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ∃ ops : List (Op n), (∀ op ∈ ops, op.valid) ∧
      ops.length = 3*n+1 ∧ (ops.map Op.nDiag).sum = n+1 ∧
      evalBatch ops (fun x : Batch r n => if x = fun _ => false then 1 else 0) =
        tensor (fun _ : Fin r => ψ) := by
  obtain ⟨ops,hv,hl,hd,he⟩ := exact_state_factorization n ψ h
  refine ⟨ops,hv,hl,hd,?_⟩
  rw [← tensor_zeroState r n, evalBatch_tensor, he]

#print axioms exact_batch_state_factorization
end
end StateFactor
