module
public import Aperiodic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card
@[expose] public section
noncomputable section
open Set Submodule BigOperators
namespace DeterminantalKneser
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
set_option linter.unusedSectionVars false

noncomputable instance quotientFintype (H : AddSubgroup G) : Fintype (G ⧸ H) := Fintype.ofFinite _
noncomputable instance quotientDecEq (H : AddSubgroup G) : DecidableEq (G ⧸ H) := Classical.decEq _
noncomputable instance subgroupFintype (H : AddSubgroup G) : Fintype H := Fintype.ofFinite _

/-- Translational stabilizer of a finite set, as the literal subgroup. -/
def weightStab (S : Finset G) : AddSubgroup G where
  carrier := {h | ∀ s:G, s∈S ↔ h+s∈S}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb s
    exact (hb s).trans (by simpa [add_assoc] using ha (b+s))
  neg_mem' := by
    intro a ha s
    exact (by simpa using (ha (-a+s)).symm)

@[simp] theorem mem_weightStab (S : Finset G) (h:G) :
    h ∈ weightStab S ↔ ∀ s:G,s∈S ↔ h+s∈S := Iff.rfl

theorem inclusion_mem_weightStab (S : Finset G) (h:G)
    (hh : ∀ s∈S,h+s∈S) : h∈weightStab S := by
  classical
  have hsub : S.image (fun s=>h+s) ⊆ S := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    exact hh t ht
  have hc : (S.image (fun s=>h+s)).card = S.card :=
    Finset.card_image_of_injective S (fun a b he => add_left_cancel he)
  have heq : S.image (fun s=>h+s) = S := Finset.eq_of_subset_of_card_le hsub hc.ge
  intro s
  constructor
  · exact hh s
  · intro hs
    rw [←heq] at hs
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hs
    exact add_left_cancel he ▸ ht

theorem quotient_aperiodic (S : Finset G) :
    Aperiodic (S.image (QuotientAddGroup.mk' (weightStab S))) := by
  classical
  let H := weightStab S
  let q := QuotientAddGroup.mk' H
  intro h hh
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective H h
  have ha : a∈H := by
    apply inclusion_mem_weightStab
    intro s hs
    have h1 := hh (q s) (Finset.mem_image_of_mem q hs)
    rw [←map_add] at h1
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp h1
    have hd : a+s-t∈H := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change q (a+s-t)=0
      rw [map_sub,←he,sub_self]
    have he' : (a+s-t)+t=a+s := sub_add_cancel _ _
    exact he' ▸ ((mem_weightStab S _).mp hd t).mp ht
  exact (QuotientAddGroup.eq_zero_iff _).mpr ha

/-- Each nonempty fiber of the quotient image has exactly |H| elements. -/
theorem quotient_fiber_card (S : Finset G)
    (y : G ⧸ weightStab S) (hy : y ∈ S.image (QuotientAddGroup.mk' (weightStab S))) :
    (S.filter (fun x => QuotientAddGroup.mk' (weightStab S) x = y)).card =
      Fintype.card (weightStab S) := by
  classical
  let H := weightStab S
  let q := QuotientAddGroup.mk' H
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hy
  let T := S.filter (fun x => q x=q s)
  let e : H ≃ (↑T : Set G) := {
    toFun := fun h => ⟨(h:G)+s,Finset.mem_filter.mpr ⟨
      ((mem_weightStab S h).mp h.2 s).mp hs,by
        rw [map_add,show q h=0 from (QuotientAddGroup.eq_zero_iff _).mpr h.2,zero_add]⟩⟩
    invFun := fun x => ⟨(x:G)-s,by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change q ((x:G)-s)=0
      rw [map_sub,(Finset.mem_filter.mp x.2).2,sub_self]⟩
    left_inv := by intro h; ext; simp
    right_inv := by intro x; ext; simp }
  have hc := Nat.card_congr e
  rw [Nat.card_coe_set_eq,Set.ncard_coe_finset,Nat.card_eq_fintype_card] at hc
  exact hc.symm

theorem quotient_card (S : Finset G) :
    S.card = Fintype.card (weightStab S) *
      (S.image (QuotientAddGroup.mk' (weightStab S))).card := by
  classical
  let H := weightStab S
  let q := QuotientAddGroup.mk' H
  change S.card = Fintype.card H*(S.image q).card
  rw [Finset.card_eq_sum_card_fiberwise (f:=q) (t:=S.image q)
    (fun s hs=>Finset.mem_image_of_mem _ hs)]
  calc
    _ = ∑ y ∈ S.image q, Fintype.card H := by
      apply Finset.sum_congr rfl
      intro y hy
      exact quotient_fiber_card S y hy
    _ = _ := by simp [Nat.mul_comm]

variable {K E : Type*} [Field K] [Fintype E] [DecidableEq E] {r:ℕ}

/-- Quotienting weights sends the actual base-sum set to its image. -/
theorem matrixBaseSums_quotient (v : E→Fin r→K) (w:E→G) (H:AddSubgroup G) :
    matrixBaseSums v ((QuotientAddGroup.mk' H) ∘ w) =
      (matrixBaseSums v w).image (QuotientAddGroup.mk' H) := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨e,he,hq⟩ := (mem_matrixBaseSums v _ y).mp hy
    refine Finset.mem_image.mpr ⟨∑ j,w (e j),?_,?_⟩
    · exact (mem_matrixBaseSums v w _).mpr ⟨e,he,rfl⟩
    · simpa only [Function.comp_apply,map_sum] using hq
  · intro hy
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨e,he,rfl⟩ := (mem_matrixBaseSums v w s).mp hs
    exact (mem_matrixBaseSums v _ _).mpr ⟨e,he,by simp [map_sum]⟩

end DeterminantalKneser
