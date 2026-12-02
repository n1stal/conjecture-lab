module
public import DescentShift
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Multiset.Sort

@[expose] public section
open Finset Polynomial
namespace BrentiHilbert

noncomputable def weakEquivSym (d q : ℕ) : WeakLabels d q ≃ Sym (Fin q) d := by
  let f : WeakLabels d q → Sym (Fin q) d := fun a=>⟨↑(List.ofFn a.val),by simp⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    apply Subtype.ext
    apply List.ofFn_injective
    have hp : List.Perm (List.ofFn a.val) (List.ofFn b.val) := Multiset.coe_eq_coe.mp (congrArg Subtype.val he)
    exact List.Perm.eq_of_sortedLE a.property.sortedLE_ofFn b.property.sortedLE_ofFn hp
  · intro b
    let l := b.val.sort
    have hl : l.length=d := by simp [l]
    let a : WeakLabels d q := ⟨fun i=>l.get (Fin.cast hl.symm i),
      by
        have hs : l.SortedLE := List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
        intro i j hij
        exact hs.monotone_get hij⟩
    refine ⟨a,Subtype.ext ?_⟩
    change (↑(List.ofFn a.val):Multiset (Fin q))=b.val
    have hh : List.ofFn a.val=l := by
      apply List.ext_get
      · simp [hl]
      · intro n hn1 hn2
        simp [a]
    rw [hh]
    exact Multiset.sort_eq _ _

theorem weak_labels_card (d q : ℕ) :
    Fintype.card (WeakLabels d q)=(q+d-1).choose d := by
  rw [Fintype.card_congr (weakEquivSym d q), Sym.card_sym_eq_choose]
  simp

theorem label_card (μ : YoungDiagram) (T : Standard μ) (q : ℕ) (h : desc μ T<q) :
    Fintype.card (Labels μ T q)=(q-desc μ T+μ.card-1).choose μ.card := by
  rw [Fintype.card_congr (shiftLabelsEquiv μ T q h),weak_labels_card]

noncomputable def schurSpecialization (μ : YoungDiagram) : ℚ[X] :=
  ∑ T : Standard μ,B μ.card (-(desc μ T:ℤ))

theorem schurSpecialization_eval_large (μ : YoungDiagram) (x : ℕ) (h:μ.card≤x) :
    (schurSpecialization μ).eval (x:ℚ)=Fintype.card (Semistandard μ (x+1)) := by
  classical
  rw [Fintype.card_congr (tableauEquiv μ (x+1)),Fintype.card_sigma]
  simp only [schurSpecialization,eval_finsetSum,Nat.cast_sum]
  apply sum_congr rfl
  intro T _
  have hd := desc_bound_total μ T
  have hlt : desc μ T<x+1 := by omega
  rw [label_card _ _ _ hlt]
  unfold B
  rw [FMPAlgebra.chooseP_eval]
  have he : ((x:ℚ)+((μ.card:ℚ)+(-(desc μ T:ℚ))))=
      ((x+1-desc μ T+μ.card-1:ℕ):ℚ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_sub hlt.le,Nat.cast_add]
    norm_num
    ring
  push_cast
  rw [he,Ring.choose_natCast]

theorem schurSpecialization_is_mathlibSSYT (μ : YoungDiagram) (x : ℕ) (h:μ.card≤x) :
    (schurSpecialization μ).eval (x:ℚ)=Nat.card (MathlibSSYT μ (x+1)) := by
  rw [schurSpecialization_eval_large μ x h,Nat.card_congr (mathlibSSYTEquiv μ (x+1)),Nat.card_eq_fintype_card]

#print axioms schurSpecialization_is_mathlibSSYT
end BrentiHilbert
