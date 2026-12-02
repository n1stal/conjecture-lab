module
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section
namespace MassProduction
abbrev Network (n : ℕ) := List (Fin n × Fin n)

def comparator {n : ℕ} {α : Type*} [LinearOrder α] (p : Fin n × Fin n) (x : Fin n → α) :
    Fin n → α :=
  if x p.2 < x p.1 then x ∘ Equiv.swap p.1 p.2 else x

def runNet {n : ℕ} {α : Type*} [LinearOrder α] :
    Network n → (Fin n → α) → (Fin n → α)
  | [], x => x
  | p::ps, x => runNet ps (comparator p x)

def liftNet {n m : ℕ} (f : Fin n → Fin m) (N : Network n) : Network m :=
  N.map (fun p => (f p.1, f p.2))

theorem runNet_append {n : ℕ} {α : Type*} [LinearOrder α] (L N : Network n) (x : Fin n → α) :
    runNet (L ++ N) x = runNet N (runNet L x) := by
  induction L generalizing x with
  | nil => rfl
  | cons p ps ih => exact ih _

theorem comparator_perm {n : ℕ} {α : Type*} [LinearOrder α] (p : Fin n × Fin n) (x : Fin n → α) :
    ∃ σ : Equiv.Perm (Fin n), comparator p x = x ∘ σ := by
  unfold comparator
  split
  · exact ⟨Equiv.swap _ _,rfl⟩
  · exact ⟨Equiv.refl _,rfl⟩

theorem runNet_perm {n : ℕ} {α : Type*} [LinearOrder α] (N : Network n) (x : Fin n → α) :
    ∃ σ : Equiv.Perm (Fin n), runNet N x = x ∘ σ := by
  induction N generalizing x with
  | nil => exact ⟨Equiv.refl _,rfl⟩
  | cons p ps ih =>
    obtain ⟨σ,hσ⟩ := comparator_perm p x
    obtain ⟨τ,hτ⟩ := ih (comparator p x)
    exact ⟨τ.trans σ,by rw [runNet,hτ,hσ];rfl⟩

theorem comparator_left {n : ℕ} {α : Type*} [LinearOrder α] (p : Fin n × Fin n) (x : Fin n → α) :
    comparator p x p.1 = min (x p.1) (x p.2) := by
  unfold comparator
  split <;> rename_i h
  · simp [min_eq_right (le_of_lt h)]
  · exact (min_eq_left (le_of_not_gt h)).symm

theorem comparator_right {n : ℕ} {α : Type*} [LinearOrder α] (p : Fin n × Fin n) (x : Fin n → α) :
    comparator p x p.2 = max (x p.1) (x p.2) := by
  unfold comparator
  split <;> rename_i h
  · simp [max_eq_left (le_of_lt h)]
  · exact (max_eq_right (le_of_not_gt h)).symm

theorem comparator_other {n : ℕ} {α : Type*} [LinearOrder α] (p : Fin n × Fin n) (x : Fin n → α)
    (i : Fin n) (h1 : i ≠ p.1) (h2 : i ≠ p.2) : comparator p x i = x i := by
  unfold comparator
  split
  · simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rfl

theorem comparator_lift {n m : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → Fin m)
    (hf : Function.Injective f) (p : Fin n × Fin n) (x : Fin m → α) :
    comparator (f p.1,f p.2) x ∘ f = comparator p (x ∘ f) := by
  funext i
  by_cases h1 : i=p.1
  · subst i; exact comparator_left _ _ |>.trans (comparator_left p (x ∘ f)).symm
  by_cases h2 : i=p.2
  · subst i; exact comparator_right _ _ |>.trans (comparator_right p (x ∘ f)).symm
  exact (comparator_other _ _ _ (hf.ne h1) (hf.ne h2)).trans (comparator_other p (x ∘ f) i h1 h2).symm

theorem runNet_lift {n m : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → Fin m)
    (hf : Function.Injective f) (N : Network n) (x : Fin m → α) :
    runNet (liftNet f N) x ∘ f = runNet N (x ∘ f) := by
  induction N generalizing x with
  | nil => rfl
  | cons p ps ih =>
    simp only [liftNet,List.map_cons,runNet]
    rw [← liftNet,ih,comparator_lift f hf]

theorem runNet_lift_other {n m : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → Fin m)
    (N : Network n) (x : Fin m → α) (i : Fin m) (hi : i ∉ Set.range f) :
    runNet (liftNet f N) x i = x i := by
  induction N generalizing x with
  | nil => rfl
  | cons p ps ih =>
    simp only [liftNet,List.map_cons,runNet]
    rw [← liftNet,ih,comparator_other]
    all_goals exact fun h => hi ⟨_,h.symm⟩

theorem comparator_map {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : Monotone f) (p : Fin n × Fin n) (x : Fin n → α) :
    f ∘ comparator p x = comparator p (f ∘ x) := by
  funext i
  by_cases h1 : i=p.1
  · subst i; simp only [Function.comp_apply,comparator_left]; exact hf.map_min
  by_cases h2 : i=p.2
  · subst i; simp only [Function.comp_apply,comparator_right]; exact hf.map_max
  simp only [Function.comp_apply,comparator_other _ _ _ h1 h2]

theorem runNet_map {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : Monotone f) (N : Network n) (x : Fin n → α) :
    f ∘ runNet N x = runNet N (f ∘ x) := by
  induction N generalizing x with
  | nil => rfl
  | cons p ps ih => rw [runNet,runNet,ih,comparator_map f hf]
end MassProduction
