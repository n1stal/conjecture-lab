module

public import BorgProof.BorgSignedANOVA
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! The actual signed rows are finite sets of ground-element/label pairs.
Full-word cylinders are an exact counting device, not a replacement family. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BorgSigned
namespace Model

open Finset Product ANOVA BorgCross.Frob
open scoped BigOperators

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

abbrev Row (α κ : Type*) := Finset (α × κ)
abbrev Family (α κ : Type*) := Finset (Row α κ)
abbrev Base (α : Type*) := Finset (Finset α)

def support (p : Row α κ) : Finset α := p.image Prod.fst

def graph (A : Finset α) (x : Word α κ) : Row α κ :=
  A.image (fun i => (i,x i))

def baseGraphs (A : Finset α) : Family α κ :=
  (Finset.univ : Finset (Word α κ)).image (graph A)

def signed (F : Base α) : Family α κ :=
  (F.erase ∅).biUnion baseGraphs

def Intersecting (I : Family α κ) : Prop :=
  ∀ p ∈ I, ∀ r ∈ I, (p∩r).Nonempty

def cylinder (p : Row α κ) : Finset (Word α κ) :=
  Finset.univ.filter fun x => p ⊆ graph Finset.univ x

def lift (I : Family α κ) : Finset (Word α κ) := I.biUnion cylinder

def star (F : Base α) (i : α) (a : κ) : Family α κ :=
  (signed F).filter fun p => (i,a) ∈ p

def baseStar (A : Finset α) (i : α) (a : κ) : Family α κ :=
  (baseGraphs A).filter fun p => (i,a) ∈ p

def bySupport (I : Family α κ) (A : Finset α) : Family α κ :=
  I.filter fun p => support p = A

def cellMass (A : Finset α) : ℚ := ((q κ)⁻¹)^(Fintype.card α - A.card)

lemma mem_graph (A : Finset α) (x : Word α κ) (i : α) (a : κ) :
    (i,a) ∈ graph A x ↔ i ∈ A ∧ x i = a := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨j,hj,he⟩
    have hji : j=i := congrArg Prod.fst he
    subst j
    exact ⟨hj,congrArg Prod.snd he⟩
  · rintro ⟨hi,ha⟩
    exact Finset.mem_image.mpr ⟨i,hi,by simp [ha]⟩

lemma support_graph (A : Finset α) (x : Word α κ) : support (graph A x) = A := by
  ext i
  unfold support
  constructor
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨⟨j,a⟩,h,he⟩
    have hji : j=i := he
    subst j
    exact ((mem_graph _ _ _ _).mp h).1
  · intro hi
    exact Finset.mem_image.mpr ⟨(i,x i),(mem_graph _ _ _ _).mpr ⟨hi,rfl⟩,rfl⟩

lemma mem_baseGraphs {A : Finset α} {p : Row α κ} :
    p∈baseGraphs A ↔ ∃ x : Word α κ, graph A x=p := by
  simp [baseGraphs]

lemma support_of_base {A : Finset α} {p : Row α κ} (hp : p∈baseGraphs A) :
    support p=A := by
  rcases mem_baseGraphs.mp hp with ⟨x,rfl⟩
  exact support_graph _ _

lemma mem_signed {F : Base α} {p : Row α κ} :
    p∈signed F ↔ support p∈F ∧ (support p).Nonempty ∧ p∈baseGraphs (support p) := by
  unfold signed
  constructor
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨A,hA,hp⟩
    rw [support_of_base hp]
    exact ⟨(Finset.mem_erase.mp hA).2,
      Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1,hp⟩
  · rintro ⟨hA,hN,hp⟩
    exact Finset.mem_biUnion.mpr
      ⟨support p,Finset.mem_erase.mpr ⟨hN.ne_empty,hA⟩,hp⟩

lemma mem_cylinder {p : Row α κ} {x : Word α κ} :
    x∈cylinder p ↔ ∀ ia∈p, x ia.1 = ia.2 := by
  unfold cylinder
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h ia hia
    exact ((mem_graph _ _ _ _).mp (h hia)).2
  · intro h ia hia
    exact (mem_graph _ _ _ _).mpr ⟨Finset.mem_univ _,h ia hia⟩

lemma cylinder_graph (A : Finset α) (x y : Word α κ) :
    y∈cylinder (graph A x) ↔ ∀ i∈A, x i=y i := by
  rw [mem_cylinder]
  constructor
  · intro h i hi
    exact (h (i,x i) ((mem_graph _ _ _ _).mpr ⟨hi,rfl⟩)).symm
  · intro h ia hia
    have hmem := (mem_graph _ _ _ _).mp hia
    exact (h ia.1 hmem.1).symm.trans hmem.2

lemma graph_eq_iff (A : Finset α) (x y : Word α κ) :
    graph A x=graph A y ↔ ∀ i∈A, x i=y i := by
  constructor
  · intro h i hi
    have hx : (i,x i)∈graph A x := (mem_graph _ _ _ _).mpr ⟨hi,rfl⟩
    rw [h] at hx
    exact ((mem_graph _ _ _ _).mp hx).2.symm
  · intro h
    ext ia
    rw [mem_graph,mem_graph]
    by_cases hi : ia.1∈A
    · simp [hi,h ia.1 hi]
    · simp [hi]

lemma cylinder_base_eq {A : Finset α} {p : Row α κ} (hp : p∈baseGraphs A) :
    cylinder p = Finset.univ.filter fun x => graph A x = p := by
  rcases mem_baseGraphs.mp hp with ⟨x,rfl⟩
  ext y
  rw [cylinder_graph,Finset.mem_filter,graph_eq_iff]
  simp [eq_comm]

lemma cylinder_nonempty {A : Finset α} {p : Row α κ} (hp : p∈baseGraphs A) :
    (cylinder p).Nonempty := by
  rcases mem_baseGraphs.mp hp with ⟨x,rfl⟩
  exact ⟨x,(cylinder_graph _ _ _).mpr (fun _ _ => rfl)⟩

lemma lift_nonempty {F : Base α} {I : Family α κ} (hI : I⊆signed F)
    (hN : I.Nonempty) : (lift I).Nonempty := by
  obtain ⟨p,hp⟩ := hN
  obtain ⟨x,hx⟩ := cylinder_nonempty ((mem_signed.mp (hI hp)).2.2)
  exact ⟨x,Finset.mem_biUnion.mpr ⟨p,hp,hx⟩⟩

lemma lift_intersecting {I : Family α κ} (hI : Intersecting I) :
    HammingIntersecting (lift I) := by
  intro x hx y hy
  rcases Finset.mem_biUnion.mp hx with ⟨p,hp,hx⟩
  rcases Finset.mem_biUnion.mp hy with ⟨r,hr,hy⟩
  obtain ⟨ia,hia⟩ := hI p hp r hr
  have hi := Finset.mem_inter.mp hia
  exact ⟨ia.1,(mem_cylinder.mp hx ia hi.1).trans (mem_cylinder.mp hy ia hi.2).symm⟩

lemma star_intersecting (F : Base α) (i : α) (a : κ) :
    Intersecting (star F i a) := by
  intro p hp r hr
  exact ⟨(i,a),Finset.mem_inter.mpr
    ⟨(Finset.mem_filter.mp hp).2,(Finset.mem_filter.mp hr).2⟩⟩

lemma star_subset (F : Base α) (i : α) (a : κ) : star F i a ⊆ signed F :=
  Finset.filter_subset _ _

lemma cellMass_pos (hq : (2:ℚ) ≤ q κ) (A : Finset α) :
    0 < cellMass (κ:=κ) A := by
  unfold cellMass
  exact pow_pos (inv_pos.mpr (q_pos hq)) _

lemma size_cellMass (hq : (2:ℚ) ≤ q κ) (A : Finset α) :
    size α κ * cellMass (κ:=κ) A = (q κ)^A.card := by
  have hA : A.card≤Fintype.card α := Finset.card_le_univ A
  have hpow : (q κ)^Fintype.card α =
      (q κ)^(Fintype.card α-A.card)*(q κ)^A.card := by
    rw [←pow_add,Nat.sub_add_cancel hA]
  rw [size_eq,cellMass,inv_pow,hpow]
  have h0 : (q κ)^(Fintype.card α-A.card) ≠ 0 := pow_ne_zero _ (q_nonzero hq)
  field_simp

lemma cellMass_eq (hq : (2:ℚ) ≤ q κ) (A : Finset α) :
    cellMass (κ:=κ) A = (q κ)^A.card / size α κ := by
  apply (eq_div_iff (size_nonzero hq)).2
  rw [mul_comm,size_cellMass hq]

lemma cylinder_mass (hq : (2:ℚ) ≤ q κ) {A : Finset α} {p : Row α κ}
    (hp : p∈baseGraphs A) : ((cylinder p).card:ℚ) * cellMass (κ:=κ) A = 1 := by
  rcases mem_baseGraphs.mp hp with ⟨x,rfl⟩
  have h := condition_rowsum hq A x
  simp_rw [condition_value] at h
  have he : Finset.univ.filter (fun y : Word α κ => ∀ i∈A, x i=y i) =
      cylinder (graph A x) := by ext y; simp [cylinder_graph]
  rw [←Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul] at h
  exact h

lemma selected_fibres_mass (hq : (2:ℚ) ≤ q κ) (A : Finset α)
    (S : Family α κ) (hS : S⊆baseGraphs A) :
    (((Finset.univ.filter fun x : Word α κ => graph A x∈S).card:ℕ):ℚ) *
      cellMass (κ:=κ) A = S.card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Word α κ)) S (graph A)
  rw [←h,Nat.cast_sum,Finset.sum_mul]
  have he : ∀ p∈S, (↑(Finset.univ.filter fun x : Word α κ => graph A x=p).card:ℚ)*
      cellMass (κ:=κ) A = 1 := by
    intro p hp
    rw [←cylinder_base_eq (hS hp)]
    exact cylinder_mass hq (hS hp)
  calc
    _ = ∑ p∈S, (1:ℚ) := Finset.sum_congr rfl he
    _ = S.card := by simp

lemma base_count (hq : (2:ℚ) ≤ q κ) (A : Finset α) :
    ((baseGraphs (κ:=κ) A).card:ℚ) = (q κ)^A.card := by
  have h := selected_fibres_mass hq A (baseGraphs A) (Subset.rfl)
  have hi : ∀ x : Word α κ, graph A x ∈ baseGraphs A :=
    fun x => mem_baseGraphs.mpr ⟨x,rfl⟩
  have hu : (Finset.univ.filter fun x : Word α κ => graph A x ∈ baseGraphs A) = Finset.univ :=
    Finset.filter_eq_self.mpr (fun x _ => hi x)
  rw [hu,Finset.card_univ] at h
  change size α κ * cellMass (κ:=κ) A = _ at h
  rw [size_cellMass hq] at h
  exact h.symm

lemma coord_count (hq : (2:ℚ) ≤ q κ) (i : α) (a : κ) :
    q κ * ((Finset.univ.filter fun x : Word α κ => x i=a).card:ℚ) = size α κ := by
  let x : Word α κ := fun _ => a
  have h := cylinder_mass hq
    (mem_baseGraphs.mpr ⟨x,rfl⟩ : graph {i} x∈baseGraphs {i})
  have he : cylinder (graph {i} x) =
      Finset.univ.filter fun y : Word α κ => y i=a := by
    ext y
    simp [cylinder_graph,x,eq_comm]
  rw [he,cellMass_eq hq,Finset.card_singleton,pow_one] at h
  have hs := size_nonzero (α:=α) hq
  field_simp at h
  linarith

lemma baseStar_scaled (hq : (2:ℚ) ≤ q κ) (A : Finset α) (i : α) (a : κ) :
    q κ * ((baseStar A i a).card:ℚ) =
      if i∈A then (q κ)^A.card else 0 := by
  by_cases hi : i∈A
  · have h := selected_fibres_mass hq A (baseStar A i a) (Finset.filter_subset _ _)
    have he : (Finset.univ.filter fun x : Word α κ => graph A x∈baseStar A i a) =
        Finset.univ.filter fun x : Word α κ => x i=a := by
      ext x
      have hx : graph A x∈baseGraphs A := mem_baseGraphs.mpr ⟨x,rfl⟩
      simp [baseStar,hx,mem_graph,hi]
    rw [he] at h
    rw [←h,ite_eq_left hi,←mul_assoc,coord_count hq,size_cellMass hq]
  · have he : baseStar A i a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp,hm⟩
      rcases mem_baseGraphs.mp hp with ⟨x,rfl⟩
      exact hi ((mem_graph _ _ _ _).mp hm).1
    simp [he,hi]

lemma support_partition {F : Base α} {I : Family α κ} (hI : I⊆signed F) :
    ∑ A∈F, (↑(bySupport I A).card:ℚ) = I.card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter I F support
  have he : I.filter (fun p => support p∈F) = I :=
    Finset.filter_eq_self.mpr fun p hp => (mem_signed.mp (hI hp)).1
  rw [he] at h
  unfold bySupport
  exact_mod_cast h

lemma star_fibre {F : Base α} {A : Finset α} (hA : A∈F) (i : α) (a : κ) :
    bySupport (star F i a) A = baseStar A i a := by
  ext p
  constructor
  · intro hp
    rcases Finset.mem_filter.mp hp with ⟨hp,hsp⟩
    rcases Finset.mem_filter.mp hp with ⟨hp,hm⟩
    have hb := (mem_signed.mp hp).2.2
    rw [hsp] at hb
    exact Finset.mem_filter.mpr ⟨hb,hm⟩
  · intro hp
    rcases Finset.mem_filter.mp hp with ⟨hb,hm⟩
    have hsp := support_of_base hb
    have hN : A.Nonempty := by
      rcases mem_baseGraphs.mp hb with ⟨x,rfl⟩
      exact ⟨i,((mem_graph _ _ _ _).mp hm).1⟩
    have hs : p∈signed F := mem_signed.mpr (by rw [hsp]; exact ⟨hA,hN,hb⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs,hm⟩,hsp⟩

def weight (F : Base α) (T : Finset α) : ℚ :=
  ∑ A∈F, if T⊆A then (q κ)^A.card else 0

lemma star_scaled (hq : (2:ℚ) ≤ q κ) (F : Base α) (i : α) (a : κ) :
    q κ * ((star F i a).card:ℚ) = weight (κ:=κ) F {i} := by
  rw [←support_partition (star_subset F i a),Finset.mul_sum]
  unfold weight
  apply Finset.sum_congr rfl
  intro A hA
  rw [star_fibre hA,baseStar_scaled hq]
  simp

section Group
variable [AddGroup κ]

def largestStar (F : Base α) : ℕ :=
  Finset.univ.sup fun i : α => (star F i (0:κ)).card

lemma star_label_card (hq : (2:ℚ) ≤ q κ) (F : Base α) (i : α) (a : κ) :
    (star F i a).card = (star F i (0:κ)).card := by
  have ha := star_scaled hq F i a
  have hb := star_scaled hq F i (0:κ)
  have he : (↑(star F i a).card:ℚ)=(star F i (0:κ)).card := by
    exact mul_left_cancel₀ (q_nonzero hq) (ha.trans hb.symm)
  exact_mod_cast he

lemma star_le_largest (hq : (2:ℚ) ≤ q κ) (F : Base α) (i : α) (a : κ) :
    (star F i a).card ≤ largestStar (κ:=κ) F := by
  rw [star_label_card hq]
  exact Finset.le_sup (f:=fun j : α => (star F j (0:κ)).card) (Finset.mem_univ i)

def translate (p : Row α κ) (t : κ) : Row α κ :=
  p.image fun ia => (ia.1,t+ia.2)

lemma translate_graph (A : Finset α) (x : Word α κ) (t : κ) :
    translate (graph A x) t = graph A (fun i => t+x i) := by
  unfold translate graph
  rw [Finset.image_image]
  rfl

lemma translate_zero (p : Row α κ) : translate p 0 = p := by
  ext ia
  simp [translate]

lemma translate_base {A : Finset α} {p : Row α κ} (hp : p∈baseGraphs A) (t : κ) :
    translate p t∈baseGraphs A := by
  rcases mem_baseGraphs.mp hp with ⟨x,rfl⟩
  rw [translate_graph]
  exact mem_baseGraphs.mpr ⟨_,rfl⟩

lemma translate_mem (p : Row α κ) (t : κ) {ia : α×κ} (h : ia∈p) :
    (ia.1,t+ia.2)∈translate p t := Finset.mem_image.mpr ⟨ia,h,rfl⟩

lemma translate_injective (t : κ) : Function.Injective (fun p : Row α κ => translate p t) := by
  intro p r h
  apply Finset.image_injective (f:=fun ia : α×κ => (ia.1,t+ia.2)) ?_ h
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  change (i,t+a)=(j,t+b) at he
  simp only [Prod.mk.injEq] at he
  exact Prod.ext he.1 (add_left_cancel he.2)

lemma shift_cells_disjoint {I : Family α κ} (hI : Intersecting I) (A : Finset α)
    (hb : ∀ p∈I, p∈baseGraphs (support p)) :
    ((bySupport I A ×ˢ (Finset.univ : Finset κ) : Finset (Row α κ × κ)) :
      Set (Row α κ × κ)).PairwiseDisjoint
      (fun pt => cylinder (translate pt.1 pt.2)) := by
  intro pt hp rt hr hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  change x∈cylinder (translate pt.1 pt.2) at hx
  change x∈cylinder (translate rt.1 rt.2) at hy
  have hpI := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
  have hrI := (Finset.mem_filter.mp (Finset.mem_product.mp hr).1).1
  have hpA := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
  have hrA := (Finset.mem_filter.mp (Finset.mem_product.mp hr).1).2
  obtain ⟨ia,hia⟩ := hI pt.1 hpI rt.1 hrI
  have hs := Finset.mem_inter.mp hia
  have h1 := mem_cylinder.mp hx _ (translate_mem _ _ hs.1)
  have h2 := mem_cylinder.mp hy _ (translate_mem _ _ hs.2)
  have ht : pt.2=rt.2 := add_right_cancel (h1.symm.trans h2)
  have hpB := hb pt.1 hpI
  have hrB := hb rt.1 hrI
  rw [hpA] at hpB
  rw [hrA] at hrB
  have hpe : graph A x=translate pt.1 pt.2 := by
    have hh := translate_base hpB pt.2
    rw [cylinder_base_eq hh] at hx
    exact (Finset.mem_filter.mp hx).2
  have hre : graph A x=translate rt.1 rt.2 := by
    have hh := translate_base hrB rt.2
    rw [cylinder_base_eq hh] at hy
    exact (Finset.mem_filter.mp hy).2
  rw [←ht] at hre
  have hpr := translate_injective pt.2 (hpe.symm.trans hre)
  exact hne (Prod.ext hpr ht)

lemma shift_membership {I : Family α κ} (hI : Intersecting I)
    {p : Row α κ} (hp : p∈I) (t : κ) (x : Word α κ)
    (hx : x∈cylinder (translate p t)) :
    x∈lift I ↔ t=0 := by
  constructor
  · intro h
    rcases Finset.mem_biUnion.mp h with ⟨r,hr,hy⟩
    obtain ⟨ia,hia⟩ := hI p hp r hr
    have hi := Finset.mem_inter.mp hia
    have h1 := mem_cylinder.mp hx _ (translate_mem _ _ hi.1)
    have h2 := mem_cylinder.mp hy _ hi.2
    have hh : t+ia.2=0+ia.2 := by simpa using h1.symm.trans h2
    exact add_right_cancel hh
  · intro h
    subst t
    rw [translate_zero] at hx
    exact Finset.mem_biUnion.mpr ⟨p,hp,hx⟩

end Group
end Model
end BorgSigned
