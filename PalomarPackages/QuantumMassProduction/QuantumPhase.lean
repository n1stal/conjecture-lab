module
public import QuantumGate
@[expose] public section
open scoped BigOperators
set_option linter.unusedSimpArgs false
namespace QuantumGate
noncomputable section

def phaseMat (z : ℂ) (a b : Bool) : ℂ :=
  if a = b then (if a then z else 1) else 0

theorem phaseMat_valid (z : ℂ) (h : Complex.normSq z = 1) :
    ∀ a b : Bool, (∑ c : Bool, star (phaseMat z c a) * phaseMat z c b) = if a=b then 1 else 0 := by
  have hs : star z * z = 1 := by
    calc
      _ = (Complex.normSq z : ℂ) := by
        rw [mul_comm]
        exact Complex.mul_conj z
      _ = 1 := by simp [h]
  change (starRingEnd ℂ) z * z = 1 at hs
  intro a b
  cases a <;> cases b <;> simp [phaseMat, hs]

theorem phase_gate_eval {W : Type*} [DecidableEq W] (i : W) (z : ℂ) (p : State W) :
    Gate.eval (.one i (phaseMat z)) p = fun x => (if x i then z else 1) * p x := by
  funext x
  cases e : x i
  · have hu : Function.update x i false = x := by rw [← e, Function.update_eq_self]
    simp [Gate.eval, phaseMat, e, hu]
  · have hu : Function.update x i true = x := by rw [← e, Function.update_eq_self]
    simp [Gate.eval, phaseMat, e, hu]

def scalarMat (z : ℂ) (a b : Bool) : ℂ := if a=b then z else 0

theorem scalarMat_valid (z : ℂ) (h : Complex.normSq z = 1) :
    ∀ a b : Bool, (∑ c : Bool, star (scalarMat z c a) * scalarMat z c b) = if a=b then 1 else 0 := by
  have hs : star z * z = 1 := by
    calc
      _ = (Complex.normSq z : ℂ) := by rw [mul_comm]; exact Complex.mul_conj z
      _ = 1 := by simp [h]
  change (starRingEnd ℂ) z * z = 1 at hs
  intro a b
  cases a <;> cases b <;> simp [scalarMat, hs]

theorem scalar_gate_eval {W : Type*} [DecidableEq W] (i : W) (z : ℂ) (p : State W) :
    Gate.eval (.one i (scalarMat z)) p = fun x => z * p x := by
  funext x
  cases e : x i
  · have hu : Function.update x i false = x := by rw [← e, Function.update_eq_self]
    simp [Gate.eval, scalarMat, e, hu]
  · have hu : Function.update x i true = x := by rw [← e, Function.update_eq_self]
    simp [Gate.eval, scalarMat, e, hu]

def phaseList {W : Type*} (l : List (W × ℂ)) : List (Gate W) :=
  l.map (fun p => .one p.1 (phaseMat p.2))

theorem phaseList_cost {W : Type*} (l : List (W × ℂ)) :
    cost (phaseList l) = 0 := by
  unfold cost phaseList
  simp [List.map_map, Function.comp_def, Gate.cost]

theorem phaseList_eval {W : Type*} [DecidableEq W] (l : List (W × ℂ)) (p : State W) :
    eval (phaseList l) p = fun x => (l.map (fun q => if x q.1 then q.2 else 1)).prod * p x := by
  induction l generalizing p with
  | nil => simp [phaseList, eval]
  | cons a l ih =>
    simp only [phaseList, List.map_cons, eval, phase_gate_eval]
    rw [← phaseList, ih]
    funext x
    simp [mul_left_comm, mul_assoc]

def joinZero {W A : Type*} (x : W → Bool) : W ⊕ A → Bool :=
  Sum.elim x (fun _ => false)

theorem joinZero_split {W A : Type*} (x : W ⊕ A → Bool)
    (h : ∀ a : A, x (.inr a)=false) :
    joinZero (fun w => x (.inl w)) = x := by
  funext s
  cases s with
  | inl w => rfl
  | inr a => exact (h a).symm

-- If the reversible operations are exact permutations, the phase sandwich
-- is diagonal on all data inputs, including arbitrary superpositions.
theorem clean_phase_sandwich {W A : Type*} [DecidableEq W] [DecidableEq A]
    (forward backward phases : List (Gate (W ⊕ A)))
    (perm : (W ⊕ A → Bool) ≃ (W ⊕ A → Bool))
    (g : (W ⊕ A → Bool) → ℂ) (f : (W → Bool) → ℂ)
    (hF : ∀ p, eval forward p = fun x => p (perm.symm x))
    (hB : ∀ p, eval backward p = fun x => p (perm x))
    (hP : ∀ p, eval phases p = fun x => g x * p x)
    (hf : ∀ x, g (perm (joinZero x)) = f x) :
    CleanImplements (forward ++ phases ++ backward) (fun p x => f x * p x) := by
  classical
  intro p
  rw [eval_append, eval_append, hF, hP, hB]
  funext x
  simp only [Equiv.symm_apply_apply]
  unfold embedClean
  by_cases h : ∀ a : A, x (.inr a)=false
  · simp only [ite_eq_left h]
    rw [← joinZero_split x h, hf]
    rfl
  · simp [h]

#print axioms clean_phase_sandwich
end
end QuantumGate
