import FranklEquivalenceWF
import Mathlib.Data.ZMod.Basic
open scoped BigOperators
noncomputable section
namespace FranklJoinImage

variable {V : Type} [DecidableEq V]

def maskImage (H : Finset (Finset V)) (B : Finset V) : Finset (Finset V) :=
  H.image (fun A => A ∪ B)

theorem mem_maskImage {H : Finset (Finset V)} {B X : Finset V} :
    X ∈ maskImage H B ↔ ∃ A ∈ H, A ∪ B = X := by simp [maskImage]

theorem union_maskImage {H : Finset (Finset V)} (h : FranklWeighted.UnionClosed H)
    {B C X Y : Finset V} (hx : X ∈ maskImage H B) (hy : Y ∈ maskImage H C) :
    X ∪ Y ∈ maskImage H (B ∪ C) := by
  obtain ⟨A,ha,rfl⟩ := mem_maskImage.mp hx
  obtain ⟨D,hd,rfl⟩ := mem_maskImage.mp hy
  apply mem_maskImage.mpr
  refine ⟨A∪D,h _ ha _ hd,?_⟩
  ext i; simp only [Finset.mem_union]
  tauto

theorem maskImage_nonempty {H : Finset (Finset V)} (hH : H.Nonempty) (B : Finset V) :
    (maskImage H B).Nonempty := by
  obtain ⟨A,ha⟩ := hH
  exact ⟨A∪B,mem_maskImage.mpr ⟨A,ha,rfl⟩⟩

theorem maskImage_mono_rank (H : Finset (Finset V)) {B C : Finset V} (hBC : B ⊆ C) :
    (maskImage H C).card ≤ (maskImage H B).card := by
  have hh : (maskImage H B).image (fun A => A∪C) = maskImage H C := by
    simp only [maskImage, Finset.image_image]
    congr 1
    funext A
    change (A ∪ B) ∪ C = A ∪ C
    rw [Finset.union_assoc,Finset.union_eq_right.mpr hBC]
  rw [← hh]
  exact Finset.card_image_le

theorem maskImage_top [Fintype V] (H : Finset (Finset V)) (hH : H.Nonempty) :
    maskImage H Finset.univ = {Finset.univ} := by
  ext A
  simp only [mem_maskImage,Finset.mem_singleton]
  have top (x : Finset V) : x ∪ Finset.univ = Finset.univ := Finset.union_eq_right.mpr (Finset.subset_univ _)
  simp only [top]
  constructor
  · rintro ⟨_,_,h⟩; exact h.symm
  · intro e; obtain ⟨x,hx⟩ := hH; exact ⟨x,hx,e.symm⟩

variable {I : Type} [Fintype I] [DecidableEq I]

def shiftedMask (B : I → Finset V) (shift : I → Equiv.Perm I)
    (S : Finset I) (t : I) : Finset V :=
  S.biUnion (fun i => B (shift i t))

omit [Fintype I] [DecidableEq I] in
theorem shiftedMask_single (B : I → Finset V) (shift : I → Equiv.Perm I) (i t : I) :
    shiftedMask B shift {i} t = B (shift i t) := by simp [shiftedMask]

omit [Fintype I] in
theorem shiftedMask_union (B : I → Finset V) (shift : I → Equiv.Perm I)
    (S T : Finset I) (t : I) :
    shiftedMask B shift (S∪T) t = shiftedMask B shift S t ∪ shiftedMask B shift T t := by
  exact Finset.union_biUnion

def branchRank (H : Finset (Finset V)) (B : I → Finset V)
    (shift : I → Equiv.Perm I) (S : Finset I) : ℕ :=
  ∏ t, (maskImage H (shiftedMask B shift S t)).card

omit [DecidableEq I] in
theorem branchRank_single (H : Finset (Finset V)) (B : I → Finset V)
    (shift : I → Equiv.Perm I) (i : I) :
    branchRank H B shift {i} = ∏ t, (maskImage H (B t)).card := by
  simp only [branchRank,shiftedMask_single]
  exact Equiv.prod_comp (shift i) (fun t => (maskImage H (B t)).card)

omit [DecidableEq I] in
/-- The singleton branches have equal ranks, and a unique rank-one marker
makes every branch with two or more selector bits strictly smaller. -/
theorem branchRank_strict [Fintype V] (H : Finset (Finset V)) (hH : H.Nonempty)
    (B : I → Finset V) (shift : I → Equiv.Perm I)
    (sep : ∀ t, Function.Injective (fun i => shift i t))
    (marker : I) (hmarker : B marker = Finset.univ)
    (hnonmarker : ∀ i ≠ marker, 1 < (maskImage H (B i)).card)
    (S : Finset I) {i j : I} (hi : i ∈ S) (hj : j ∈ S) (hij : i≠j) :
    branchRank H B shift S < ∏ t, (maskImage H (B t)).card := by
  let t := (shift j).symm marker
  have ht : shift j t = marker := (shift j).apply_symm_apply marker
  have hne : shift i t ≠ marker := by
    intro eq
    exact hij (sep t (eq.trans ht.symm))
  have htop : shiftedMask B shift S t = Finset.univ := by
    have hs : B (shift j t) ⊆ shiftedMask B shift S t := by
      intro z hz
      exact Finset.mem_biUnion.mpr ⟨j,hj,hz⟩
    rw [ht,hmarker] at hs
    exact Finset.eq_univ_iff_forall.mpr (fun z => hs (Finset.mem_univ z))
  have hw : ∀ a : I, (maskImage H (shiftedMask B shift S a)).card ≤
      (maskImage H (B (shift i a))).card := by
    intro a
    apply maskImage_mono_rank
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨i,hi,hz⟩
  have hs : (maskImage H (shiftedMask B shift S t)).card <
      (maskImage H (B (shift i t))).card := by
    rw [htop,maskImage_top H hH,Finset.card_singleton]
    exact hnonmarker _ hne
  let f (a : I) := (maskImage H (shiftedMask B shift S a)).card
  let g (a : I) := (maskImage H (B (shift i a))).card
  have hp : ∀ a, 0 < f a := fun a => Finset.card_pos.mpr (maskImage_nonempty hH _)
  have hh : ∏ a,f a < ∏ a,g a := by
    apply Finset.prod_lt_prod₀
    · intro a _; exact hp a
    · intro a _; exact hw a
    · exact ⟨t,Finset.mem_univ _,hs⟩
  unfold branchRank
  rw [← Equiv.prod_comp (shift i) (fun t => (maskImage H (B t)).card)]
  exact hh

#print axioms union_maskImage
#print axioms maskImage_mono_rank
#print axioms branchRank_single
#print axioms branchRank_strict
end FranklJoinImage
