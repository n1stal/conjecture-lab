module
public import StateFactor
@[expose] public section
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace QuantumGate
noncomputable section

abbrev State (W : Type*) := (W → Bool) → ℂ

inductive Gate (W : Type*)
  | one (i : W) (U : Bool → Bool → ℂ)
  | cx (c t : W)

def Gate.valid {W : Type*} : Gate W → Prop
  | .one _ U => ∀ a b, (∑ c : Bool, star (U c a) * U c b) = if a=b then 1 else 0
  | .cx c t => c ≠ t

def Gate.cost {W : Type*} : Gate W → ℕ
  | .one .. => 0
  | .cx .. => 1

def Gate.eval {W : Type*} [DecidableEq W] (g : Gate W) (s : State W) : State W :=
  match g with
  | .one i U => fun x => ∑ b : Bool, U (x i) b * s (Function.update x i b)
  | .cx c t => fun x => s (Function.update x t (x t ^^ x c))

def eval {W : Type*} [DecidableEq W] : List (Gate W) → State W → State W
  | [], s => s
  | g :: gs, s => eval gs (g.eval s)

def cost {W : Type*} (gs : List (Gate W)) := (gs.map Gate.cost).sum

theorem eval_append {W : Type*} [DecidableEq W] (gs hs : List (Gate W)) (p : State W) :
    eval (gs ++ hs) p = eval hs (eval gs p) := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih => exact ih (g.eval p)

theorem cost_append {W : Type*} (gs hs : List (Gate W)) :
    cost (gs ++ hs) = cost gs + cost hs := by simp [cost]

def Gate.map {W V : Type*} (e : W ↪ V) : Gate W → Gate V
  | .one i U => .one (e i) U
  | .cx c t => .cx (e c) (e t)

theorem Gate.map_valid {W V : Type*} (e : W ↪ V) (g : Gate W) (h : g.valid) :
    (g.map e).valid := by
  cases g with
  | one i U => exact h
  | cx c t => exact fun hct => h (e.injective hct)

theorem Gate.map_cost {W V : Type*} (e : W ↪ V) (g : Gate W) :
    (g.map e).cost = g.cost := by cases g <;> rfl

theorem map_cost {W V : Type*} (e : W ↪ V) (gs : List (Gate W)) :
    cost (gs.map (Gate.map e)) = cost gs := by
  simp [cost, List.map_map, Function.comp_def, Gate.map_cost]

theorem update_comp_emb {W V : Type*} [DecidableEq W] [DecidableEq V]
    (e : W ↪ V) (x : V → Bool) (i : W) (b : Bool) :
    (fun j => Function.update x (e i) b (e j)) = Function.update (fun j => x (e j)) i b := by
  funext j
  by_cases h : j=i
  · subst j; simp
  · simp [Function.update, h, show e j ≠ e i from fun ee => h (e.injective ee)]

-- Embed a subsystem state along left wires, with clean zero-valued right wires.
def embedClean {W A : Type*} (p : State W) : State (W ⊕ A) := by
  classical
  exact fun x => if ∀ a, x (.inr a)=false then p (fun w => x (.inl w)) else 0

theorem map_left_gate {W A : Type*} [DecidableEq W] [DecidableEq A]
    (g : Gate W) (p : State W) :
    (g.map Function.Embedding.inl).eval (embedClean (A:=A) p) = embedClean (g.eval p) := by
  classical
  funext x
  have hu (i : W) (b : Bool) : (∀ a : A, Function.update x (.inl i) b (.inr a) = false) ↔
      ∀ a : A, x (.inr a) = false := by simp [Function.update]
  have hu2 (i : W) (b : Bool) : (∀ a : A, Function.update x (Function.Embedding.inl i) b (.inr a) = false) ↔
      ∀ a : A, x (.inr a) = false := hu i b
  by_cases h : ∀ a : A, x (.inr a) = false
  · cases g with
    | one i U =>
      simp only [Gate.map, Gate.eval, embedClean, hu, hu2, ite_eq_left h]
      apply Finset.sum_congr rfl
      intro b hb
      congr 1
      exact congrArg p (update_comp_emb Function.Embedding.inl x i b)
    | cx c t =>
      simp only [Gate.map, Gate.eval, embedClean, hu, hu2, ite_eq_left h]
      try exact congrArg p (update_comp_emb Function.Embedding.inl x t (x (.inl t) ^^ x (.inl c)))
  · cases g with
    | one i U => simp [Gate.map, Gate.eval, embedClean, hu, hu2, h]
    | cx c t => simp [Gate.map, Gate.eval, embedClean, hu, hu2, h]

theorem map_left_eval {W A : Type*} [DecidableEq W] [DecidableEq A]
    (gs : List (Gate W)) (p : State W) :
    eval (gs.map (Gate.map Function.Embedding.inl)) (embedClean (A:=A) p) = embedClean (eval gs p) := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih => simp [eval, map_left_gate, ih]

def CleanImplements {W A : Type*} [DecidableEq W] [DecidableEq A]
    (gs : List (Gate (W ⊕ A))) (F : State W → State W) : Prop :=
  ∀ p, eval gs (embedClean p) = embedClean (F p)

theorem clean_append {W A : Type*} [DecidableEq W] [DecidableEq A]
    {gs hs : List (Gate (W ⊕ A))} {F G : State W → State W}
    (h : CleanImplements gs F) (k : CleanImplements hs G) :
    CleanImplements (gs ++ hs) (G ∘ F) := by
  intro p
  rw [eval_append, h, k]
  rfl

#print axioms clean_append
end
end QuantumGate
