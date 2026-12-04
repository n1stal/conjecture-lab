module

public import BorgProof.BorgSignedEnergy
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-! Equality filtering and literal signed-row star structure, including the
three-coordinate binary incidence obstruction. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BorgSigned
namespace Strict

open Finset Product ANOVA Model Energy
open scoped BigOperators

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
variable [AddGroup κ]

def sameIncidence (F : Base α) (i j : α) : Prop :=
  ∀ A∈F, i∈A ↔ j∈A

def Exceptional (F : Base α) : Prop :=
  Fintype.card κ=2 ∧ 0<largestStar (κ:=κ) F ∧
    ∃ i j l : α, i≠j ∧ i≠l ∧ j≠l ∧ sameIncidence F i j ∧ sameIncidence F i l ∧
      (star F i (0:κ)).card=largestStar (κ:=κ) F

def IsStar (F : Base α) (I : Family α κ) : Prop :=
  ∃ i : α, ∃ a : κ, I=star F i a

def StrictEKR (F : Base α) : Prop :=
  ∀ I : Family α κ, I⊆signed F → Intersecting I →
    I.card=largestStar (κ:=κ) F → IsStar F I

lemma largest_attained (F : Base α) (hM : 0<largestStar (κ:=κ) F) :
    ∃ i : α, (star F i (0:κ)).card=largestStar (κ:=κ) F := by
  have hn : (Finset.univ:Finset α).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    unfold largestStar at hM
    rw [he,Finset.sup_empty] at hM
    exact (Nat.lt_irrefl 0 hM)
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup _ hn
    (fun i : α => (star F i (0:κ)).card)
  exact ⟨i,he.symm⟩

lemma component_singleton (hq : (2:ℚ)≤q κ) {F : Base α} {I : Family α κ}
    (hsub : I⊆signed F) (hI : Intersecting I)
    (he : I.card=largestStar (κ:=κ) F) (hM : 0<largestStar (κ:=κ) F)
    (hno : ¬Exceptional (κ:=κ) F)
    (T : Finset α) (hT : T.Nonempty) (hE : 0<E (component T (centered (lift I)))) :
    T.card=1 := by
  obtain ⟨hd,hB⟩ := equality_ledgers hq hsub hI he hM
  have hel := eigen_equality hq (lift_intersecting hI) hd T hT hE
  have hw := weight_equality hq F I hB T hT hE
  by_contra hcard
  have hc : 1<T.card := by have := Finset.card_pos.mpr hT; omega
  have hq2 : q κ=2 := by
    by_contra hh
    have hs := eigen_strict hq T hc (Or.inl (lt_of_le_of_ne hq (Ne.symm hh)))
    rw [hel] at hs
    exact (lt_irrefl _ hs)
  have hct : 3≤T.card := by
    by_contra hh
    have hh' : T.card=2 := by omega
    have hs := eigen_strict hq T hc (Or.inr hh')
    rw [hel] at hs
    exact (lt_irrefl _ hs)
  obtain ⟨i,hi⟩ := hT
  have hr : 1<(T.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨j,l,hj,hl,hjl⟩ := Finset.one_lt_card_iff.mp hr
  have hji := (Finset.mem_erase.mp hj).1
  have hli := (Finset.mem_erase.mp hl).1
  have hj' := (Finset.mem_erase.mp hj).2
  have hl' := (Finset.mem_erase.mp hl).2
  obtain ⟨hmi,hai⟩ := incidence_equality hq F T hw i hi
  obtain ⟨_,haj⟩ := incidence_equality hq F T hw j hj'
  obtain ⟨_,hal⟩ := incidence_equality hq F T hw l hl'
  have hij : sameIncidence F i j := fun A hA =>
    ⟨fun ha => hai A hA ha hj',fun ha => haj A hA ha hi⟩
  have hil : sameIncidence F i l := fun A hA =>
    ⟨fun ha => hai A hA ha hl',fun ha => hal A hA ha hi⟩
  have hkc : Fintype.card κ=2 := by unfold q at hq2; exact_mod_cast hq2
  exact hno ⟨hkc,hM,i,j,l,Ne.symm hji,Ne.symm hli,hjl,hij,hil,hmi⟩

lemma singleton_representation (hq : (2:ℚ)≤q κ) {F : Base α} {I : Family α κ}
    (hsub : I⊆signed F) (hI : Intersecting I)
    (he : I.card=largestStar (κ:=κ) F) (hM : 0<largestStar (κ:=κ) F)
    (hno : ¬Exceptional (κ:=κ) F) :
    ∃ g : α→κ→ℚ, ∀ x : Word α κ,
      ind (lift I) x = density (lift I)+∑ i : α, g i (x i) := by
  let h := centered (lift I)
  let singletons : Finset (Finset α) := Finset.univ.image fun i : α => ({i}:Finset α)
  have hzero (T : Finset α) (hT : T∉singletons) : ∀ x : Word α κ, component T h x=0 := by
    by_cases heT : T=∅
    · subst T
      exact fun x => congrFun (centered_empty hq (lift I)) x
    · have hn := Finset.nonempty_iff_ne_empty.mpr heT
      by_cases hE : E (component T h)=0
      · exact E_zero hq _ hE
      · have hc := component_singleton hq hsub hI he hM hno T hn
          (lt_of_le_of_ne (E_nonneg hq _) (Ne.symm hE))
        obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
        exact (hT (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.symm⟩)).elim
  let g : α→κ→ℚ := fun i a => component {i} h (fun _ => a)
  refine ⟨g,?_⟩
  intro x
  have hde := decomposition h x
  have hs : singletons⊆Finset.univ := Finset.subset_univ _
  have hs' : ∑ T∈singletons, component T h x = ∑ T : Finset α, component T h x :=
    Finset.sum_subset hs (fun T _ hn => hzero T hn x)
  rw [←hs'] at hde
  have hi : Set.InjOn (fun i : α => ({i}:Finset α)) (↑(Finset.univ:Finset α) : Set α) := by
    intro i _ j _ hh
    simpa using hh
  unfold singletons at hde
  rw [Finset.sum_image hi] at hde
  have hg (i : α) : component {i} h x=g i (x i) := by
    apply component_depends
    intro j hj
    rw [Finset.mem_singleton.mp hj]
  simp_rw [hg] at hde
  change (∑ i : α, g i (x i))=ind (lift I) x-density (lift I) at hde
  linarith

lemma sum_update_diff (g : α→κ→ℚ) (x : Word α κ) (i : α) (a : κ) :
    (∑ j : α, g j (Function.update x i a j))-(∑ j : α, g j (x j)) =
      g i a-g i (x i) := by
  rw [←Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

lemma boolean_additive_single (g : α→κ→ℚ) (c : ℚ) (f : Word α κ→ℚ)
    (hrep : ∀ x, f x=c+∑ i : α, g i (x i))
    (hbool : ∀ x, f x=0 ∨ f x=1)
    (hnon : ∃ x y, f x≠f y) :
    ∃ i : α, ∀ x y, x i=y i → f x=f y := by
  obtain ⟨i,a,ha⟩ : ∃ i : α, ∃ a : κ, g i a≠g i 0 := by
    by_contra h
    have hc (j : α) (a : κ) : g j a=g j 0 := by
      by_contra hn
      exact h ⟨j,a,hn⟩
    obtain ⟨x,y,hxy⟩ := hnon
    apply hxy
    rw [hrep x,hrep y]
    simp_rw [hc]
  have hconst (j : α) (hj : j≠i) (b : κ) : g j b=g j 0 := by
    by_contra hb
    obtain ⟨a0,a1,hi⟩ : ∃ a0 a1 : κ, g i a0<g i a1 := by
      rcases lt_or_gt_of_ne ha with hh|hh
      · exact ⟨a,0,hh⟩
      · exact ⟨0,a,hh⟩
    obtain ⟨b0,b1,hj'⟩ : ∃ b0 b1 : κ, g j b0<g j b1 := by
      rcases lt_or_gt_of_ne hb with hh|hh
      · exact ⟨b,0,hh⟩
      · exact ⟨0,b,hh⟩
    let x0 : Word α κ := Function.update (Function.update (fun _ => 0) i a0) j b0
    let x1 := Function.update x0 i a1
    let x2 := Function.update x1 j b1
    have hx0 : x0 i=a0 := by simp [x0,Function.update_of_ne (Ne.symm hj)]
    have hx1 : x1 j=b0 := by simp [x1,x0,Function.update_of_ne hj]
    have h01 := sum_update_diff g x0 i a1
    have h12 := sum_update_diff g x1 j b1
    change (∑ k : α, g k (x1 k))-(∑ k : α, g k (x0 k))=g i a1-g i (x0 i) at h01
    change (∑ k : α, g k (x2 k))-(∑ k : α, g k (x1 k))=g j b1-g j (x1 j) at h12
    rw [hx0] at h01
    rw [hx1] at h12
    have hf01 : f x0<f x1 := by rw [hrep x0,hrep x1]; linarith
    have hf12 : f x1<f x2 := by rw [hrep x1,hrep x2]; linarith
    rcases hbool x0 with h0|h0 <;> rcases hbool x1 with h1|h1 <;>
      rcases hbool x2 with h2|h2 <;> linarith
  refine ⟨i,?_⟩
  intro x y hxy
  rw [hrep x,hrep y]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j=i
  · subst j
    rw [hxy]
  · rw [hconst j hj (x j),hconst j hj (y j)]

lemma exists_nonzero_label (hq : (2:ℚ)≤q κ) : ∃ a : κ, a≠0 := by
  have hn : 1<Fintype.card κ := by unfold q at hq; exact_mod_cast (show (1:ℚ)<Fintype.card κ by linarith)
  obtain ⟨a,b,hab⟩ := Fintype.one_lt_card_iff.mp hn
  by_cases ha : a=0
  · exact ⟨b,by simpa [ha] using Ne.symm hab⟩
  · exact ⟨a,ha⟩

lemma dictator_from_single (hq : (2:ℚ)≤q κ) {U : Finset (Word α κ)}
    (hU : HammingIntersecting U) (hN : U.Nonempty)
    (i : α) (hdep : ∀ x y : Word α κ, x i=y i → ind U x=ind U y) :
    ∃ a : κ, ∀ x : Word α κ, x∈U ↔ x i=a := by
  obtain ⟨x,hx⟩ := hN
  obtain ⟨b,hb⟩ := exists_nonzero_label hq
  refine ⟨x i,?_⟩
  intro y
  constructor
  · intro hy
    by_contra hn
    let z : Word α κ := fun j => if j=i then y i else b+x j
    have hzi : z i=y i := by simp [z]
    have hz : z∈U := by
      have he := hdep z y hzi
      by_contra hh
      simp [ind,hy,hh] at he
    obtain ⟨j,hj⟩ := hU x hx z hz
    by_cases hj' : j=i
    · subst j
      exact hn (hzi ▸ hj.symm)
    · have he : x j=b+x j := by simpa [z,hj'] using hj
      apply hb
      exact add_right_cancel (by simpa using he.symm : b+x j=0+x j)
  · intro hy
    have he := hdep y x hy
    by_contra hn
    simp [ind,hx,hn] at he

theorem maximum_is_star (hq : (2:ℚ)≤q κ) {F : Base α} {I : Family α κ}
    (hsub : I⊆signed F) (hI : Intersecting I)
    (he : I.card=largestStar (κ:=κ) F) (hM : 0<largestStar (κ:=κ) F)
    (hno : ¬Exceptional (κ:=κ) F) : IsStar F I := by
  obtain ⟨g,hg⟩ := singleton_representation hq hsub hI he hM hno
  have hnI : I.Nonempty := Finset.card_pos.mp (he.symm ▸ hM)
  have hnU := lift_nonempty hsub hnI
  have hU := lift_intersecting hI
  have hbool : ∀ x : Word α κ, ind (lift I) x=0 ∨ ind (lift I) x=1 := by
    intro x
    by_cases hx : x∈lift I <;> simp [ind,hx]
  have hnon : ∃ x y : Word α κ, ind (lift I) x≠ind (lift I) y := by
    obtain ⟨x,hx⟩ := hnU
    obtain ⟨b,hb⟩ := exists_nonzero_label hq
    let y : Word α κ := fun j => b+x j
    have hy : y∉lift I := by
      intro hy
      obtain ⟨j,hj⟩ := hU x hx y hy
      have hh : b+x j=0+x j := by simpa [y] using hj.symm
      exact hb (add_right_cancel hh)
    exact ⟨x,y,by simp [ind,hx,hy]⟩
  obtain ⟨i,hi⟩ := boolean_additive_single g (density (lift I)) (ind (lift I)) hg hbool hnon
  obtain ⟨a,ha⟩ := dictator_from_single hq hU hnU i hi
  have hstar : I⊆star F i a := by
    intro p hp
    have hsp := hsub hp
    have hpB := (mem_signed.mp hsp).2.2
    obtain ⟨x,hx⟩ := mem_baseGraphs.mp hpB
    have hxC : x∈cylinder p := by rw [←hx]; exact (cylinder_graph _ _ _).mpr (fun _ _ => rfl)
    have hxU : x∈lift I := Finset.mem_biUnion.mpr ⟨p,hp,hxC⟩
    have hxa := (ha x).mp hxU
    have hmem : i∈support p := by
      by_contra hn
      obtain ⟨b,hb⟩ := exists_nonzero_label hq
      let y := Function.update x i (b+a)
      have hC : y∈cylinder p := by
        rw [←hx,cylinder_graph]
        intro j hj
        have hji : j≠i := by intro hh; subst j; exact hn hj
        simp [y,Function.update_of_ne hji]
      have hyU : y∈lift I := Finset.mem_biUnion.mpr ⟨p,hp,hC⟩
      have hya := (ha y).mp hyU
      have hh : b+a=0+a := by simpa [y] using hya
      exact hb (add_right_cancel hh)
    apply Finset.mem_filter.mpr
    refine ⟨hsp,?_⟩
    rw [←hx,mem_graph]
    exact ⟨hmem,hxa⟩
  have hCard := star_le_largest hq F i a
  rw [←he] at hCard
  exact ⟨i,a,Finset.eq_of_subset_of_card_le hstar hCard⟩

end Strict
end BorgSigned
