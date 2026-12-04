module
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Push

@[expose] public section
/-! Actual one-disjunction families; minimal nonempty valid core has a permutation
of sole internal neighbours. Source-only draft pending guarded kernel replay. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HornSingle
open Finset
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

def Valid (B : α → Finset α) (A : Finset α) : Prop :=
  ∀ x ∈ A, ∃ y ∈ A, y ∈ B x

noncomputable def family (B : α → Finset α) : Finset (Finset α) := by
  classical exact univ.filter (Valid B)

theorem mem_family {B : α → Finset α} {A : Finset α} :
    A ∈ family B ↔ Valid B A := by
  classical simp [family]

theorem valid_union {B : α → Finset α} {A C : Finset α}
    (hA : Valid B A) (hC : Valid B C) : Valid B (A ∪ C) := by
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨y,hy,hB⟩ := hA x hx
    exact ⟨y,mem_union_left _ hy,hB⟩
  · obtain ⟨y,hy,hB⟩ := hC x hx
    exact ⟨y,mem_union_right _ hy,hB⟩

theorem exists_minimal (B : α → Finset α)
    (hn : ∃ A, Valid B A ∧ A.Nonempty) :
    ∃ C : Finset α, Valid B C ∧ C.Nonempty ∧
      ∀ A, Valid B A → A.Nonempty → A ⊆ C → A = C := by
  classical
  let F : Finset (Finset α) := (family B).filter Finset.Nonempty
  have hnF : F.Nonempty := by
    obtain ⟨A,hA,ha⟩ := hn
    exact ⟨A,mem_filter.mpr ⟨mem_family.mpr hA,ha⟩⟩
  obtain ⟨C,hCF,hmin⟩ := F.exists_min_image Finset.card hnF
  have hc := mem_filter.mp hCF
  refine ⟨C,mem_family.mp hc.1,hc.2,?_⟩
  intro A hA ha hAC
  apply Finset.eq_of_subset_of_card_le hAC
  exact hmin A (mem_filter.mpr ⟨mem_family.mpr hA,ha⟩)

theorem sole_predecessor {B : α → Finset α} {C : Finset α}
    (hC : Valid B C) (_hc : C.Nonempty)
    (hmin : ∀ A, Valid B A → A.Nonempty → A ⊆ C → A=C)
    (x : α) (hx : x∈C) :
    ∃ y ∈ C, ∀ z ∈ C, z ∈ B y ↔ z=x := by
  classical
  by_cases hn : (C.erase x).Nonempty
  · have hun : ¬ Valid B (C.erase x) := by
      intro h
      have he := hmin (C.erase x) h hn (erase_subset _ _)
      have hh : x∈C.erase x := he.symm ▸ hx
      simp at hh
    simp only [Valid] at hun
    push Not at hun
    obtain ⟨y,hy,hno⟩ := hun
    have hyc : y∈C := mem_of_mem_erase hy
    obtain ⟨w,hw,hwB⟩ := hC y hyc
    have hwx : w=x := by
      by_contra h
      exact hno w (mem_erase.mpr ⟨h,hw⟩) hwB
    refine ⟨y,hyc,?_⟩
    intro z hz
    constructor
    · intro hzB
      by_contra h
      exact hno z (mem_erase.mpr ⟨h,hz⟩) hzB
    · intro h
      simpa [h,hwx] using hwB
  · have hsingle : C={x} := by
      ext z
      constructor
      · intro hz
        have : z=x := by
          by_contra h
          exact hn ⟨z,mem_erase.mpr ⟨h,hz⟩⟩
        simp [this]
      · intro hz
        have : z=x := by simpa using hz
        simpa [this] using hx
    obtain ⟨w,hw,hwB⟩ := hC x hx
    have hwx : w=x := by simpa [hsingle] using hw
    refine ⟨x,hx,?_⟩
    intro z hz
    have hzx : z=x := by simpa [hsingle] using hz
    constructor
    · intro _
      exact hzx
    · intro _
      simpa [hzx,hwx] using hwB

/-- Every vertex of a minimal nonempty valid row has exactly one internal
neighbour; the resulting map is a permutation, not necessarily assumed a cycle. -/
theorem minimal_permutation {B : α → Finset α} {C : Finset α}
    (hC : Valid B C) (hc : C.Nonempty)
    (hmin : ∀ A, Valid B A → A.Nonempty → A ⊆ C → A=C) :
    ∃ g : α → α, Set.InjOn g (↑C : Set α) ∧
      (∀ x ∈ C, g x∈C) ∧
      ∀ x ∈ C, ∀ y ∈ C, y∈B x ↔ y=g x := by
  classical
  let γ := {x : α // x∈C}
  let p : γ → γ := fun x => ⟨Classical.choose (sole_predecessor hC hc hmin x.val x.property),
      (Classical.choose_spec (sole_predecessor hC hc hmin x.val x.property)).1⟩
  have hp (x : γ) (z : α) (hz : z∈C) : z∈B (p x).val ↔ z=x.val :=
    (Classical.choose_spec (sole_predecessor hC hc hmin x.val x.property)).2 z hz
  have hpinj : Function.Injective p := by
    intro a b hab
    apply Subtype.ext
    have ha : a.val∈B (p a).val := (hp a a.val a.property).mpr rfl
    rw [hab] at ha
    exact (hp b a.val a.property).mp ha
  have hpsurj : Function.Surjective p := Finite.injective_iff_surjective.mp hpinj
  let e : γ ≃ γ := Equiv.ofBijective p ⟨hpinj,hpsurj⟩
  let g : α → α := fun x => if hx : x∈C then (e.symm ⟨x,hx⟩).val else x
  have hg (x : α) (hx : x∈C) : g x=(e.symm ⟨x,hx⟩).val := by simp [g,hx]
  refine ⟨g,?_,?_,?_⟩
  · intro a ha b hb hab
    change a∈C at ha
    change b∈C at hb
    rw [hg a ha,hg b hb] at hab
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext hab))
  · intro x hx
    rw [hg x hx]
    exact (e.symm ⟨x,hx⟩).property
  · intro x hx y hy
    rw [hg x hx]
    have he : p (e.symm ⟨x,hx⟩)=⟨x,hx⟩ := e.apply_symm_apply _
    simpa only [he] using hp (e.symm ⟨x,hx⟩) y hy

end HornSingle
