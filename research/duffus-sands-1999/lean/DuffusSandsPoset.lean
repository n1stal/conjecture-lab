module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Order
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Minimal

@[expose] public section
noncomputable section
namespace DuffusSands
open scoped BigOperators
universe u
variable {α : Type u} [Fintype α] [DecidableEq α] [PartialOrder α]
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-- Actual finite order ideals, as subsets of the finite poset. -/
def Lower (I : Finset α) : Prop :=
  ∀ ⦃x y : α⦄, y ∈ I → x ≤ y → x ∈ I

def ideals (α : Type u) [Fintype α] [DecidableEq α] [PartialOrder α] :
    Finset (Finset α) := by
  classical
  exact Finset.univ.powerset.filter Lower

@[simp] lemma mem_ideals {I : Finset α} : I ∈ ideals α ↔ Lower I := by
  classical
  simp [ideals, Finset.mem_powerset]

def lowerCone (b : α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => x ≤ b)

def strictUpper (a : α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => a < x)

def minima (α : Type u) [Fintype α] [DecidableEq α] [PartialOrder α] :
    Finset α := by
  classical
  exact Finset.univ.filter (fun a => ∀ x, x ≤ a → x = a)

@[simp] lemma mem_lowerCone {x b : α} : x ∈ lowerCone b ↔ x ≤ b := by
  classical
  simp [lowerCone]

@[simp] lemma mem_strictUpper {x a : α} : x ∈ strictUpper a ↔ a < x := by
  classical
  simp [strictUpper]

@[simp] lemma mem_minima {a : α} : a ∈ minima α ↔ ∀ x, x ≤ a → x = a := by
  classical
  simp [minima]

lemma lowerCone_lower (b : α) : Lower (lowerCone b) := by
  intro x y hy hxy
  exact mem_lowerCone.mpr (hxy.trans (mem_lowerCone.mp hy))

lemma lower_union {I K : Finset α} (hI : Lower I) (hK : Lower K) :
    Lower (I ∪ K) := by
  intro x y hy hxy
  rcases Finset.mem_union.mp hy with h | h
  · exact Finset.mem_union_left _ (hI h hxy)
  · exact Finset.mem_union_right _ (hK h hxy)

lemma lowerCone_injective : Function.Injective (lowerCone (α := α)) := by
  intro a b h
  have ha : a ∈ lowerCone b := h ▸ mem_lowerCone.mpr le_rfl
  have hb : b ∈ lowerCone a := h.symm ▸ mem_lowerCone.mpr le_rfl
  exact le_antisymm (mem_lowerCone.mp ha) (mem_lowerCone.mp hb)

lemma lowerCone_card_lt {a b : α} (h : a < b) :
    (lowerCone a).card < (lowerCone b).card := by
  apply Finset.card_lt_card
  refine lt_of_le_of_ne ?_ ?_
  · intro x hx
    exact mem_lowerCone.mpr ((mem_lowerCone.mp hx).trans h.le)
  · intro he
    have hb : b ∈ lowerCone b := mem_lowerCone.mpr le_rfl
    rw [← he] at hb
    exact h.not_ge (mem_lowerCone.mp hb)

lemma min_below (b : α) : ∃ a ∈ minima α, a ≤ b := by
  classical
  suffices H : ∀ n : ℕ, ∀ x : α, (lowerCone x).card = n →
      ∃ a ∈ minima α, a ≤ x from H _ b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    by_cases hm : x ∈ minima α
    · exact ⟨x, hm, le_rfl⟩
    · have hmin : ¬ ∀ a, a ≤ x → a = x := by simpa using hm
      have hex : ∃ a, a ≤ x ∧ a ≠ x := by
        by_contra h
        apply hmin
        intro a ha
        by_contra hne
        exact h ⟨a, ha, hne⟩
      obtain ⟨a, ha, hne⟩ := hex
      have hax : a < x := lt_of_le_of_ne ha hne
      have hlt := lowerCone_card_lt hax
      rw [hx] at hlt
      obtain ⟨c, hc, hca⟩ := ih _ hlt a rfl
      exact ⟨c, hc, hca.trans ha⟩

def containing (a : α) : Finset (Finset α) := by
  classical
  exact (ideals α).filter (fun I => a ∈ I)

def surplusIdeals (a : α) : Finset (Finset α) := by
  classical
  exact (ideals α).filter (fun I => ∃ b ∈ I, a < b)

def u (a : α) : ℕ := (containing a).card
def delta (a : α) : ℕ := (surplusIdeals a).card

@[simp] lemma mem_containing {a : α} {I : Finset α} :
    I ∈ containing a ↔ Lower I ∧ a ∈ I := by
  classical
  simp [containing]

@[simp] lemma mem_surplusIdeals {a : α} {I : Finset α} :
    I ∈ surplusIdeals a ↔ Lower I ∧ ∃ b ∈ I, a < b := by
  classical
  simp [surplusIdeals]

lemma u_le_delta {a b : α} (hab : a < b) : u b ≤ delta a := by
  apply Finset.card_le_card
  intro I hI
  obtain ⟨hl, hb⟩ := mem_containing.mp hI
  exact mem_surplusIdeals.mpr ⟨hl, b, hb, hab⟩

lemma strictUpper_le_delta (a : α) : (strictUpper a).card ≤ delta a := by
  unfold delta
  apply Finset.card_le_card_of_injOn lowerCone
  · intro b hb
    exact mem_surplusIdeals.mpr ⟨lowerCone_lower b, b, mem_lowerCone.mpr le_rfl,
      mem_strictUpper.mp hb⟩
  · exact lowerCone_injective.injOn

/-- The exact minimal-element filter surplus (not a lower estimate). -/
lemma minimal_balance {a : α} (ha : a ∈ minima α) :
    2 * u a = (ideals α).card + delta a := by
  classical
  let L := (ideals α).filter (fun I => a ∉ I)
  let R := (containing a).filter (fun I => I ∉ surplusIdeals a)
  have hLR : L.card = R.card := by
    refine Finset.card_bij' (fun I _ => insert a I) (fun I _ => I.erase a) ?_ ?_ ?_ ?_
    · intro I hI
      have h := Finset.mem_filter.mp hI
      have hl := mem_ideals.mp h.1
      have hlow : Lower (insert a I) := by
        intro x y hy hxy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Finset.mem_insert.mpr (Or.inl (mem_minima.mp ha x hxy))
        · exact Finset.mem_insert_of_mem (hl hy' hxy)
      apply Finset.mem_filter.mpr
      refine ⟨mem_containing.mpr ⟨hlow, Finset.mem_insert_self _ _⟩, ?_⟩
      intro hs
      obtain ⟨_, b, hb, hab⟩ := mem_surplusIdeals.mp hs
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact lt_irrefl _ hab
      · exact h.2 (hl hb' hab.le)
    · intro I hI
      have h := Finset.mem_filter.mp hI
      obtain ⟨hl, hIa⟩ := mem_containing.mp h.1
      have hlow : Lower (I.erase a) := by
        intro x y hy hxy
        have hy' := Finset.mem_erase.mp hy
        apply Finset.mem_erase.mpr
        refine ⟨?_, hl hy'.2 hxy⟩
        intro hxa
        subst x
        exact h.2 (mem_surplusIdeals.mpr ⟨hl, y, hy'.2,
          lt_of_le_of_ne hxy (Ne.symm hy'.1)⟩)
      exact Finset.mem_filter.mpr ⟨mem_ideals.mpr hlow, Finset.notMem_erase _ _⟩
    · intro I hI
      have haI := (Finset.mem_filter.mp hI).2
      simp [haI]
    · intro I hI
      have haI := (mem_containing.mp (Finset.mem_filter.mp hI).1).2
      exact Finset.insert_erase haI
  have hpart1 : u a + L.card = (ideals α).card := by
    exact Finset.card_filter_add_card_filter_not (s := ideals α) (fun I => a ∈ I)
  have hsubset : surplusIdeals a ⊆ containing a := by
    intro I hI
    obtain ⟨hl, b, hb, hab⟩ := mem_surplusIdeals.mp hI
    exact mem_containing.mpr ⟨hl, hl hb hab.le⟩
  have he : (containing a).filter (fun I => I ∈ surplusIdeals a) =
      surplusIdeals a := by
    ext I
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · exact fun h => Finset.mem_filter.mpr ⟨hsubset h, h⟩
  have hpart2 := Finset.card_filter_add_card_filter_not
    (s := containing a) (fun I => I ∈ surplusIdeals a)
  rw [he] at hpart2
  change delta a + R.card = u a at hpart2
  omega

/-- Explicit injection I ↦ (I ∪ ↓b, I ∩ ↓b). -/
lemma ideal_count_bound (b : α) :
    (ideals α).card ≤ u b * 2 ^ (lowerCone b).card := by
  classical
  let D := lowerCone b
  let f : Finset α → Finset α × Finset α := fun I => (I ∪ D, I ∩ D)
  have hinj : Function.Injective f := by
    intro I K h
    have hU := congrArg Prod.fst h
    have hI := congrArg Prod.snd h
    change I ∪ D = K ∪ D at hU
    change I ∩ D = K ∩ D at hI
    ext x
    by_cases hx : x ∈ D
    · have hh := congrArg (fun Q : Finset α => x ∈ Q) hI
      simpa [hx] using iff_of_eq hh
    · have hh := congrArg (fun Q : Finset α => x ∈ Q) hU
      simpa [hx] using iff_of_eq hh
  have hbound : (ideals α).card ≤ ((containing b).product D.powerset).card := by
    apply Finset.card_le_card_of_injOn f
    · intro I hI
      apply Finset.mem_product.mpr
      refine ⟨mem_containing.mpr ⟨lower_union (mem_ideals.mp hI)
        (lowerCone_lower b), Finset.mem_union_right _ (mem_lowerCone.mpr le_rfl)⟩, ?_⟩
      exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · exact hinj.injOn
  simpa [D, u, Finset.card_product, Finset.card_powerset] using hbound

#print axioms minimal_balance
#print axioms ideal_count_bound
end DuffusSands
end
