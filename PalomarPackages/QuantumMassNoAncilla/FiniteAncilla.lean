module
public import QuantumGate
@[expose] public section
open scoped BigOperators
set_option linter.unusedSimpArgs false
namespace QuantumGate
noncomputable section

def ancOfWire {W A : Type*} : W ⊕ A → Finset A
  | .inl _ => ∅
  | .inr a => {a}

def Gate.ancOf {W A : Type*} [DecidableEq A] : Gate (W ⊕ A) → Finset A
  | .one i _ => ancOfWire i
  | .cx c t => ancOfWire c ∪ ancOfWire t

def ancOfCircuit {W A : Type*} [DecidableEq A] : List (Gate (W ⊕ A)) → Finset A
  | [] => ∅
  | g::gs => g.ancOf ∪ ancOfCircuit gs

def ancEmbedding {W A : Type*} (s : Finset A) : W ⊕ {a // a ∈ s} ↪ W ⊕ A where
  toFun := Sum.elim Sum.inl (fun a => Sum.inr a.val)
  inj' := by
    intro x y h
    cases x <;> cases y <;> simp at *
    all_goals aesop

def restrictWire {W A : Type*} [DecidableEq A] (s : Finset A) (w : W ⊕ A)
    (h : ancOfWire w ⊆ s) : W ⊕ {a // a ∈ s} :=
  match w with
  | .inl w => .inl w
  | .inr a => .inr ⟨a, h (by simp [ancOfWire])⟩

theorem restrictWire_map {W A : Type*} [DecidableEq A] (s : Finset A) (w : W ⊕ A)
    (h : ancOfWire w ⊆ s) : ancEmbedding s (restrictWire s w h) = w := by
  cases w <;> rfl

def restrictGate {W A : Type*} [DecidableEq A] (s : Finset A) (g : Gate (W ⊕ A))
    (h : g.ancOf ⊆ s) : Gate (W ⊕ {a // a ∈ s}) :=
  match g with
  | .one i U => .one (restrictWire s i h) U
  | .cx c t => .cx (restrictWire s c (Finset.Subset.trans Finset.subset_union_left h))
              (restrictWire s t (Finset.Subset.trans Finset.subset_union_right h))

theorem restrictGate_map {W A : Type*} [DecidableEq A] (s : Finset A) (g : Gate (W ⊕ A))
    (h : g.ancOf ⊆ s) : (restrictGate s g h).map (ancEmbedding s) = g := by
  cases g with
  | one i U =>
    have h' : ancOfWire i ⊆ s := h
    exact congrArg (fun j => Gate.one j U) (restrictWire_map s i h')
  | cx c t => simp [restrictGate, Gate.map, restrictWire_map]

def restrictCircuit {W A : Type*} [DecidableEq A] (s : Finset A) (gs : List (Gate (W ⊕ A)))
    (h : ancOfCircuit gs ⊆ s) : List (Gate (W ⊕ {a // a ∈ s})) :=
  match gs with
  | [] => []
  | g::gs => restrictGate s g (Finset.Subset.trans Finset.subset_union_left h) ::
              restrictCircuit s gs (Finset.Subset.trans Finset.subset_union_right h)

theorem restrictCircuit_map {W A : Type*} [DecidableEq A] (s : Finset A) (gs : List (Gate (W ⊕ A)))
    (h : ancOfCircuit gs ⊆ s) : (restrictCircuit s gs h).map (Gate.map (ancEmbedding s)) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [restrictCircuit, restrictGate_map, ih]

def extendZero {W V : Type*} (e : W ↪ V) (x : W → Bool) : V → Bool :=
  Function.extend e x (fun _ => false)

theorem extendZero_apply {W V : Type*} (e : W ↪ V) (x : W → Bool) (i : W) :
    extendZero e x (e i) = x i := e.injective.extend_apply _ _ _

theorem extendZero_update {W V : Type*} [DecidableEq W] [DecidableEq V] (e : W ↪ V)
    (x : W → Bool) (i : W) (b : Bool) :
    extendZero e (Function.update x i b) = Function.update (extendZero e x) (e i) b := by
  funext j
  by_cases h : ∃ k, e k=j
  · obtain ⟨k,rfl⟩ := h
    rw [extendZero_apply]
    by_cases he : k=i
    · subst k; simp
    · simp [Function.update, he, show e k ≠ e i from fun h' => he (e.injective h'), extendZero_apply]
  · have hh : j ≠ e i := fun e' => h ⟨i,e'.symm⟩
    simp [extendZero, Function.extend_apply' _ _ _ h, Function.update_of_ne hh]

theorem map_gate_project {W V : Type*} [DecidableEq W] [DecidableEq V]
    (e : W ↪ V) (g : Gate W) (p : State V) (x : W → Bool) :
    (g.map e).eval p (extendZero e x) = g.eval (p ∘ extendZero e) x := by
  cases g <;> simp [Gate.map, Gate.eval, extendZero_apply, extendZero_update, Function.comp_def]

theorem map_eval_project {W V : Type*} [DecidableEq W] [DecidableEq V]
    (e : W ↪ V) (gs : List (Gate W)) (p : State V) :
    eval (gs.map (Gate.map e)) p ∘ extendZero e = eval gs (p ∘ extendZero e) := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, eval]
    rw [ih]
    have hp : (g.map e).eval p ∘ extendZero e = g.eval (p ∘ extendZero e) := by
      funext x
      exact map_gate_project e g p x
    rw [hp]

theorem embedClean_project {W A : Type*} [DecidableEq A] (s : Finset A) (p : State W) :
    embedClean (A:=A) p ∘ extendZero (ancEmbedding s) = embedClean (A:={a // a ∈ s}) p := by
  classical
  funext x
  have hf (w : W) : extendZero (ancEmbedding s) x (.inl w) = x (.inl w) :=
    extendZero_apply (ancEmbedding s) x (.inl w)
  have h : (∀ a : A, extendZero (ancEmbedding s) x (.inr a)=false) ↔
      ∀ a : {a // a∈s}, x (.inr a)=false := by
    constructor
    · intro h a
      exact (extendZero_apply (ancEmbedding s) x (.inr a)).symm.trans (h a.val)
    · intro h a
      by_cases ha : a∈s
      · exact (extendZero_apply (ancEmbedding s) x (.inr ⟨a,ha⟩)).trans (h ⟨a,ha⟩)
      · have he : ¬∃ t, ancEmbedding (W:=W) s t = Sum.inr a := by
          rintro ⟨t,ht⟩
          cases t with
          | inl w => cases ht
          | inr b =>
            have hh : b.val = a := Sum.inr.inj ht
            exact ha (hh ▸ b.property)
        exact Function.extend_apply' _ _ _ he
  simp [embedClean, Function.comp_def, h, hf]

theorem Gate.valid_of_map {W V : Type*} (e : W ↪ V) (g : Gate W) (h : (g.map e).valid) : g.valid := by
  cases g with
  | one i U => exact h
  | cx c t => exact fun he => h (congrArg e he)

theorem finite_ancilla_compress {W A : Type*} [DecidableEq W] [DecidableEq A]
    (gs : List (Gate (W ⊕ A))) (h : ∀ g ∈ gs, g.valid) (F : State W → State W)
    (hf : CleanImplements gs F) :
    ∃ s : Finset A, ∃ hs : List (Gate (W ⊕ {a // a∈s})),
      (∀ g ∈ hs, g.valid) ∧ cost hs = cost gs ∧ CleanImplements hs F := by
  let s := ancOfCircuit gs
  let hs := restrictCircuit s gs (Finset.Subset.refl _)
  have he : hs.map (Gate.map (ancEmbedding s)) = gs := restrictCircuit_map s gs _
  refine ⟨s,hs,?_,?_,?_⟩
  · intro g hg
    apply Gate.valid_of_map (ancEmbedding s)
    apply h
    rw [← he]
    exact List.mem_map.mpr ⟨g,hg,rfl⟩
  · rw [← he, map_cost]
  · intro p
    have e := map_eval_project (ancEmbedding s) hs (embedClean (A:=A) p)
    rw [he,hf,embedClean_project,embedClean_project] at e
    exact e.symm

#print axioms finite_ancilla_compress
end
end QuantumGate
