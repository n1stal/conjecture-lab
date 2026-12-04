module
public import HornSingleCore
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Exact rank symmetry of implication masks for a partial permutation, via
inclusion-exclusion and a signed-rank reversing involution. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HornSingle
open Finset
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

def Obeys (edge : α → α → Prop) (T : Finset α) : Prop :=
  ∀ a b, edge a b → a∈T → b∈T

noncomputable def basic (C : Finset α) (edge : α → α → Prop) :
    Finset (Finset α) := by
  classical exact C.powerset.filter (Obeys edge)

theorem mem_basic {C : Finset α} {edge : α → α → Prop} {T : Finset α} :
    T∈basic C edge ↔ T⊆C ∧ Obeys edge T := by
  classical simp [basic]

theorem empty_basic (C : Finset α) (edge : α → α → Prop) :
    ∅∈basic C edge := by
  rw [mem_basic]
  exact ⟨empty_subset _,by simp [Obeys]⟩

def score (C T : Finset α) : ℤ := 2*(T.card : ℤ)-(C.card : ℤ)

def flipFree (C P N T : Finset α) : Finset α := P ∪ (C \ (P ∪ N ∪ T))

noncomputable def fixedMasks (C P N : Finset α) : Finset (Finset α) := by
  classical exact C.powerset.filter (fun T => P⊆T ∧ Disjoint T N)

theorem mem_fixedMasks {C P N T : Finset α} :
    T∈fixedMasks C P N ↔ T⊆C ∧ P⊆T ∧ Disjoint T N := by
  classical simp [fixedMasks]

theorem flip_fixed {C P N T : Finset α} (hN : N⊆C)
    (hT : T∈fixedMasks C P N) :
    flipFree C P N T∈fixedMasks C P N ∧
    flipFree C P N (flipFree C P N T)=T ∧
    (flipFree C P N T).card+T.card=C.card-N.card+P.card := by
  classical
  obtain ⟨ht,hp,hd⟩ := mem_fixedMasks.mp hT
  have hpC := hp.trans ht
  have hdPN : Disjoint P N := hd.mono_left hp
  have noTN (x : α) : x∈T → x∉N := by
    intro hx hn
    exact (disjoint_left.mp hd) hx hn
  have noPN (x : α) : x∈P → x∉N := fun hx => noTN x (hp hx)
  have hu : flipFree C P N T∪T=C\N := by
    ext x
    have h₁ := @ht x
    have h₂ := @hp x
    have h₃ := @hpC x
    have h₄ := noTN x
    simp only [flipFree,mem_union,mem_sdiff]
    tauto
  have hi : flipFree C P N T∩T=P := by
    ext x
    have h₁ := @hp x
    simp only [flipFree,mem_union,mem_sdiff,mem_inter]
    tauto
  refine ⟨mem_fixedMasks.mpr ⟨?_,?_,?_⟩,?_,?_⟩
  · intro x hx
    have h₁ := @hpC x
    simp only [flipFree,mem_union,mem_sdiff] at hx
    tauto
  · intro x hx
    exact mem_union_left _ hx
  · rw [disjoint_left]
    intro x hx hn
    have h₁ := noPN x
    simp only [flipFree,mem_union,mem_sdiff] at hx
    tauto
  · ext x
    have h₁ := @ht x
    have h₂ := @hp x
    have h₃ := @hpC x
    have h₄ := noTN x
    simp only [flipFree,mem_union,mem_sdiff]
    tauto
  · have he := card_union_add_card_inter (flipFree C P N T) T
    rw [hu,hi,card_sdiff_of_subset hN] at he
    exact he.symm

theorem fixed_score_zero {C P N : Finset α} (hN : N⊆C)
    (heq : P.card=N.card) :
    ∑ T∈fixedMasks C P N, score C T=0 := by
  classical
  apply Finset.sum_involution (fun T _ => flipFree C P N T)
  · intro T hT
    have h := (flip_fixed hN hT).2.2
    have hnc := card_le_card hN
    simp only [score]
    omega
  · intro T hT hs hh
    have h := (flip_fixed hN hT).2.2
    have hnc := card_le_card hN
    rw [hh] at h
    simp only [score] at hs
    omega
  · intro T hT
    exact (flip_fixed hN hT).1
  · intro T hT
    exact (flip_fixed hN hT).2.1

noncomputable def badMasks (C : Finset α) (g : α→α) (x : α) :
    Finset (Finset α) := by
  classical exact C.powerset.filter (fun T => x∈T ∧ g x∉T)

theorem mem_badMasks {C : Finset α} {g : α→α} {x : α} {T : Finset α} :
    T∈badMasks C g x ↔ T⊆C ∧ x∈T ∧ g x∉T := by
  classical simp [badMasks]

theorem bad_intersection {C R : Finset α} {g : α→α}
    (hR : R.Nonempty) :
    R.inf' hR (badMasks C g) = fixedMasks C R (R.image g) := by
  classical
  ext T
  rw [Finset.mem_inf',mem_fixedMasks]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := hR
    refine ⟨(mem_badMasks.mp (h x hx)).1,?_,?_⟩
    · intro y hy
      exact (mem_badMasks.mp (h y hy)).2.1
    · rw [disjoint_left]
      intro y hyT hyR
      obtain ⟨z,hz,hzg⟩ := mem_image.mp hyR
      exact (mem_badMasks.mp (h z hz)).2.2 (hzg.symm ▸ hyT)
  · intro h x hx
    rw [mem_badMasks]
    refine ⟨h.1,h.2.1 hx,?_⟩
    intro hgT
    exact (disjoint_left.mp h.2.2) hgT (mem_image_of_mem g hx)

def edgeOf (D : Finset α) (g : α→α) (a b : α) : Prop :=
  a∈D ∧ b=g a

theorem basic_rank (C D : Finset α) (g : α→α)
    (hDC : D⊆C) (hgC : ∀ x∈C,g x∈C) (hg : Set.InjOn g (↑C:Set α)) :
    2*(∑ T∈basic C (edgeOf D g), T.card) =
      C.card*(basic C (edgeOf D g)).card := by
  classical
  let Z := D.biUnion (badMasks C g)
  have hZ : Z⊆C.powerset := by
    intro T hT
    obtain ⟨x,hx,hTx⟩ := mem_biUnion.mp hT
    exact mem_powerset.mpr (mem_badMasks.mp hTx).1
  have hbase : basic C (edgeOf D g)=C.powerset\Z := by
    ext T
    simp only [mem_basic,mem_sdiff,mem_powerset]
    constructor
    · intro h
      refine ⟨h.1,?_⟩
      intro hT
      obtain ⟨x,hx,hTx⟩ := mem_biUnion.mp hT
      have hb := mem_badMasks.mp hTx
      exact hb.2.2 (h.2 x (g x) ⟨hx,rfl⟩ hb.2.1)
    · rintro ⟨hTC,hn⟩
      refine ⟨hTC,?_⟩
      intro a b hab ha
      change a∈D ∧ b=g a at hab
      by_contra hb
      exact hn (mem_biUnion.mpr ⟨a,hab.1,mem_badMasks.mpr
        ⟨hTC,ha,by simpa [hab.2] using hb⟩⟩)
  have hZ0 : ∑ T∈Z,score C T=0 := by
    unfold Z
    rw [Finset.inclusion_exclusion_sum_biUnion]
    apply Finset.sum_eq_zero
    intro R _
    have hR : R.val.Nonempty := (mem_filter.mp R.property).2
    have hRD : R.val⊆D := mem_powerset.mp (mem_filter.mp R.property).1
    have hNC : R.val.image g⊆C := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact hgC y (hDC (hRD hy))
    have hcard : R.val.card=(R.val.image g).card := by
      symm
      exact card_image_of_injOn (fun x hx y hy hxy =>
        hg (hDC (hRD hx)) (hDC (hRD hy)) hxy)
    rw [bad_intersection hR,fixed_score_zero hNC hcard,smul_zero]
  have hfull : ∑ T∈C.powerset,score C T=0 := by
    have h := fixed_score_zero (C:=C) (P:=∅) (N:=∅) (empty_subset _) (by simp)
    simpa [fixedMasks] using h
  have hs : ∑ T∈basic C (edgeOf D g),score C T=0 := by
    rw [hbase]
    have he := Finset.sum_sdiff (f:=score C) hZ
    simpa [hZ0,hfull] using he
  have he : (2:ℤ)*(∑ T∈basic C (edgeOf D g), (T.card:ℤ))-
      (C.card:ℤ)*((basic C (edgeOf D g)).card:ℤ)=0 := by
    simpa [score,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_const,
      nsmul_eq_mul,mul_comm] using hs
  exact_mod_cast sub_eq_zero.mp he

end HornSingle
