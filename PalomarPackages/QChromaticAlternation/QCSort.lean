module
public import QCMarked
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.Tuple.Basic
@[expose] public section
open Finset Function
namespace QC
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Perm (V:Type*) [Fintype V] := Fin (Fintype.card V) ≃ V

def keyLT (f:V→ℕ) (τ:Perm V) (a b:V) : Prop :=
  f a < f b ∨ (f a=f b ∧ τ.symm b < τ.symm a)

theorem key_irrefl (f:V→ℕ) (τ:Perm V) (a:V) : ¬ keyLT f τ a a := by simp [keyLT]
theorem key_trans (f:V→ℕ) (τ:Perm V) {a b c:V}
    (h: keyLT f τ a b) (h': keyLT f τ b c) : keyLT f τ a c := by
  unfold keyLT at *
  rcases h with h|⟨h,h2⟩ <;> rcases h' with h'|⟨h',h2'⟩
  · exact Or.inl (lt_trans h h')
  · left; omega
  · left; omega
  · right; exact ⟨h.trans h',lt_trans h2' h2⟩

theorem key_total (f:V→ℕ) (τ:Perm V) {a b:V} (h:a≠b) :
    keyLT f τ a b ∨ keyLT f τ b a := by
  rcases lt_trichotomy (f a) (f b) with hh|hh|hh
  · exact Or.inl (Or.inl hh)
  · rcases lt_or_gt_of_ne (fun h' => h (τ.symm.injective h')) with h1|h1
    · exact Or.inr (Or.inr ⟨hh.symm,h1⟩)
    · exact Or.inl (Or.inr ⟨hh,h1⟩)
  · exact Or.inr (Or.inl hh)

instance (f:V→ℕ) (τ:Perm V) (a b:V) : Decidable (keyLT f τ a b) :=
  inferInstanceAs (Decidable (f a < f b ∨ (f a=f b ∧ τ.symm b < τ.symm a)))

def keyRank (f:V→ℕ) (τ:Perm V) (a:V) : Fin (Fintype.card V) :=
  ⟨(univ.filter (fun b => keyLT f τ b a)).card,card_lt_card (by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
    intro h
    have hh : a∈(univ.filter fun b => keyLT f τ b a) := by rw [h]; exact mem_univ _
    exact key_irrefl f τ a (mem_filter.mp hh).2)⟩

theorem keyRank_lt (f:V→ℕ) (τ:Perm V) {a b:V} (h:keyLT f τ a b) :
    keyRank f τ a < keyRank f τ b := by
  change (univ.filter (fun v => keyLT f τ v a)).card <
    (univ.filter (fun v => keyLT f τ v b)).card
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _,key_trans f τ (mem_filter.mp hv).2 h⟩
  · intro he
    have ha : a∈univ.filter (fun v => keyLT f τ v b) := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [←he] at ha
    exact key_irrefl f τ a (mem_filter.mp ha).2

theorem keyRank_inj (f:V→ℕ) (τ:Perm V) : Injective (keyRank f τ) := by
  intro a b h
  by_contra hab
  rcases key_total f τ hab with h1|h2
  · exact (lt_irrefl _ (h ▸ keyRank_lt f τ h1))
  · exact (lt_irrefl _ (h.symm ▸ keyRank_lt f τ h2))

noncomputable def sortPerm (f:V→ℕ) (τ:Perm V) : Perm V :=
  (Equiv.ofBijective (keyRank f τ) ⟨keyRank_inj f τ,
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivFin V)).mp (keyRank_inj f τ)⟩).symm

theorem sortPerm_rank (f:V→ℕ) (τ:Perm V) (v:V) :
    (sortPerm f τ).symm v = keyRank f τ v := rfl

theorem sortPerm_iff (f:V→ℕ) (τ:Perm V) (a b:V) :
    (sortPerm f τ).symm a < (sortPerm f τ).symm b ↔ keyLT f τ a b := by
  rw [sortPerm_rank,sortPerm_rank]
  constructor
  · intro h
    have hab : a≠b := by intro h';subst b;exact lt_irrefl _ h
    rcases key_total f τ hab with h1|h2
    · exact h1
    · exact False.elim (lt_asymm h (keyRank_lt f τ h2))
  · exact keyRank_lt f τ

theorem sortPerm_sorted (f:V→ℕ) (τ:Perm V) {i j:Fin (Fintype.card V)} (h:i<j) :
    keyLT f τ (sortPerm f τ i) (sortPerm f τ j) := by
  apply (sortPerm_iff f τ _ _).mp
  simpa

theorem sortPerm_unique (f:V→ℕ) (τ σ:Perm V)
    (h:∀ i j:Fin (Fintype.card V),i<j→keyLT f τ (σ i) (σ j)) :
    sortPerm f τ = σ := by
  have hkey : ∀ a b:V, σ.symm a < σ.symm b ↔ keyLT f τ a b := by
    intro a b
    constructor
    · intro hh
      simpa using h (σ.symm a) (σ.symm b) hh
    · intro hh
      by_contra hn
      have hle:=le_of_not_gt hn
      rcases eq_or_lt_of_le hle with he|hl
      · have hab:=σ.symm.injective he
        subst a; exact key_irrefl f τ b hh
      · have hb:=h (σ.symm b) (σ.symm a) hl
        simp only [Equiv.apply_symm_apply] at hb
        exact key_irrefl f τ a (key_trans f τ hh hb)
  -- Both inverse permutations are increasing bijections relative to the same total order.
  have hmono : StrictMono (fun i => (sortPerm f τ).symm (σ i)) := by
    intro i j hij
    exact (sortPerm_iff f τ _ _).mpr (h i j hij)
  have hall : ∀ i, (sortPerm f τ).symm (σ i) = i := by
    intro i
    exact Fin.eq_of_val_eq (by
      have hh := StrictMono.id_le hmono i
      -- use the inverse monotone map for reverse inequality
      have hmono' : StrictMono (fun i => σ.symm (sortPerm f τ i)) := by
        intro a b hab
        exact (hkey _ _).mpr (sortPerm_sorted f τ hab)
      have h' := StrictMono.id_le hmono' ((sortPerm f τ).symm (σ i))
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h'
      exact le_antisymm h' hh)
  apply Equiv.ext
  intro i
  exact (sortPerm f τ).symm.injective (by simpa using (hall i).symm)

end QC
