module
public import HornSingleAssociation

@[expose] public section
/-! Actual exterior fibres of the full satisfying family. The conclusion is
the exact all-finite-ground question of Gowers, FUNC3 (February 2016). -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HornSingle
open Finset
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def fibre (B : α→Finset α) (C U : Finset α) :
    Finset (Finset α) := by
  classical exact C.powerset.filter (fun T => Valid B (U∪T))

theorem mem_fibre {B : α→Finset α} {C U T : Finset α} :
    T∈fibre B C U ↔ T⊆C ∧ Valid B (U∪T) := by
  classical simp [fibre]

noncomputable def active (B : α→Finset α) (C U : Finset α) : Finset α := by
  classical exact C.filter (fun x => Disjoint (B x) U)

theorem mem_active {B : α→Finset α} {C U : Finset α} {x : α} :
    x∈active B C U ↔ x∈C ∧ Disjoint (B x) U := by
  classical simp [active]

theorem fibre_upper (B : α→Finset α) (C U : Finset α) (g : α→α)
    (hgC : ∀ x∈C,g x∈C)
    (hgB : ∀ x∈C,∀ y∈C, y∈B x ↔ y=g x) :
    UpperWithin (fibre B C U) (basic C (edgeOf (active B C U) g)) := by
  classical
  refine ⟨?_,?_⟩
  · intro T hT
    obtain ⟨hTC,hvalid⟩ := mem_fibre.mp hT
    refine mem_basic.mpr ⟨hTC,?_⟩
    intro a b he ha
    obtain ⟨hact,rfl⟩ := he
    have hd := (mem_active.mp hact).2
    obtain ⟨y,hy,hyB⟩ := hvalid a (mem_union_right _ ha)
    rcases mem_union.mp hy with hy|hy
    · exact ((disjoint_left.mp hd) hyB hy).elim
    · have hye := (hgB a (hTC ha) y (hTC hy)).mp hyB
      simpa [hye] using hy
  · intro T hT V hV hTV
    obtain ⟨hTC,hvalid⟩ := mem_fibre.mp hT
    obtain ⟨hVC,hob⟩ := mem_basic.mp hV
    refine mem_fibre.mpr ⟨hVC,?_⟩
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · obtain ⟨y,hy,hyB⟩ := hvalid a (mem_union_left _ ha)
      refine ⟨y,?_,hyB⟩
      rcases mem_union.mp hy with hy|hy
      · exact mem_union_left _ hy
      · exact mem_union_right _ (hTV hy)
    · have haC := hVC ha
      by_cases hd : Disjoint (B a) U
      · have hgV := hob a (g a) ⟨mem_active.mpr ⟨haC,hd⟩,rfl⟩ ha
        exact ⟨g a,mem_union_right _ hgV,(hgB a haC (g a) (hgC a haC)).mpr rfl⟩
      · obtain ⟨y,hyB,hyU⟩ := not_disjoint_iff.mp hd
        exact ⟨y,mem_union_left _ hyU,hyB⟩

theorem fibre_rank (B : α→Finset α) (C U : Finset α) (g : α→α)
    (hg : Set.InjOn g (↑C:Set α)) (hgC : ∀ x∈C,g x∈C)
    (hgB : ∀ x∈C,∀ y∈C,y∈B x ↔ y=g x) :
    C.card*(fibre B C U).card≤2*(∑ T∈fibre B C U,T.card) := by
  exact upper_rank C (active B C U) g (fun x hx => (mem_active.mp hx).1)
    hgC hg _ (fibre_upper B C U g hgC hgB)

noncomputable def rowFibre (B : α→Finset α) (C U : Finset α) :
    Finset (Finset α) := by
  classical exact (family B).filter (fun A => A\C=U)

theorem rowFibre_eq_image (B : α→Finset α) (C U : Finset α)
    (hd : Disjoint U C) :
    rowFibre B C U=(fibre B C U).image (fun T => U∪T) := by
  classical
  ext A
  simp only [rowFibre,mem_filter,mem_family,mem_image,mem_fibre]
  constructor
  · rintro ⟨hA,hU⟩
    have he : U∪(A∩C)=A := by
      rw [← hU]
      ext x
      simp only [mem_union,mem_sdiff,mem_inter]
      tauto
    exact ⟨A∩C,⟨inter_subset_right,he.symm ▸ hA⟩,he⟩
  · rintro ⟨T,⟨hTC,hT⟩,rfl⟩
    refine ⟨hT,?_⟩
    ext x
    have hx := @hTC x
    have hn : x∈U → x∉C := fun hu hc => (disjoint_left.mp hd) hu hc
    simp only [mem_sdiff,mem_union]
    tauto

theorem rowFibre_rank (B : α→Finset α) (C U : Finset α) (g : α→α)
    (hd : Disjoint U C)
    (hg : Set.InjOn g (↑C:Set α)) (hgC : ∀ x∈C,g x∈C)
    (hgB : ∀ x∈C,∀ y∈C,y∈B x ↔ y=g x) :
    C.card*(rowFibre B C U).card≤2*(∑ A∈rowFibre B C U,(A∩C).card) := by
  classical
  have hT (T : Finset α) (hT : T∈fibre B C U) : (U∪T)∩C=T := by
    ext x
    have hx := @(mem_fibre.mp hT).1 x
    have hn : x∈U → x∉C := fun hu hc => (disjoint_left.mp hd) hu hc
    simp only [mem_union,mem_inter]
    tauto
  have hinj : Set.InjOn (fun T : Finset α => U∪T) (↑(fibre B C U):Set (Finset α)) := by
    intro T ht V hv he
    change T∈fibre B C U at ht
    change V∈fibre B C U at hv
    have hh := congrArg (fun A => A∩C) he
    simpa only [hT T ht,hT V hv] using hh
  rw [rowFibre_eq_image B C U hd,card_image_of_injOn hinj,sum_image hinj]
  have he : (∑ T∈fibre B C U,((U∪T)∩C).card)=∑ T∈fibre B C U,T.card := by
    apply sum_congr rfl
    intro T ht
    rw [hT T ht]
  rw [he]
  exact fibre_rank B C U g hg hgC hgB

/-- Uniform incidence balance on every minimal nonempty valid core. -/
theorem minimal_core_balance (B : α→Finset α) (C : Finset α)
    (hC : Valid B C) (hc : C.Nonempty)
    (hmin : ∀ A, Valid B A → A.Nonempty → A⊆C → A=C) :
    C.card*(family B).card≤2*(∑ x∈C,(withBit (family B) x).card) := by
  classical
  obtain ⟨g,hg,hgC,hgB⟩ := minimal_permutation hC hc hmin
  let D : Finset (Finset α) := (family B).image (fun A=>A\C)
  have hmaps : ∀ A∈family B,A\C∈D := fun A ha => mem_image_of_mem _ ha
  have hd (U : Finset α) (hU : U∈D) : Disjoint U C := by
    obtain ⟨A,_,rfl⟩ := mem_image.mp hU
    exact sdiff_disjoint
  have h := sum_le_sum (s:=D) fun U hU =>
    rowFibre_rank B C U g (hd U hU) hg hgC hgB
  rw [← Finset.mul_sum,← Finset.mul_sum] at h
  have hcount : (∑ U∈D,(rowFibre B C U).card)=(family B).card := by
    simpa only [rowFibre,card_eq_sum_ones] using
      (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1:ℕ)))
  have hsum : (∑ U∈D,∑ A∈rowFibre B C U,(A∩C).card)=
      ∑ A∈family B,(A∩C).card := by
    simpa [rowFibre] using
      (Finset.sum_fiberwise_of_maps_to hmaps (fun A => (A∩C).card))
  rw [hcount,hsum] at h
  have hbits : (∑ x∈C,(withBit (family B) x).card)=∑ A∈family B,(A∩C).card := by
    calc
      _ = ∑ x∈C,∑ A∈family B,if x∈A then 1 else 0 := by
        simp only [withBit,card_eq_sum_ones,sum_filter]
      _ = ∑ A∈family B,∑ x∈C,if x∈A then 1 else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro A hA
        rw [← sum_filter]
        have he : C.filter (fun x=>x∈A)=A∩C := by
          ext x
          simp only [mem_filter,mem_inter]
          tauto
        simp [he]
  rwa [← hbits] at h

/-- Affirmative answer to Gowers' one-Horn-disjunction question, for every
finite directed neighbour system. Includes empty clauses and loops. -/
theorem gowers_one_disjunction (B : α→Finset α)
    (hn : ∃ A, Valid B A ∧ A.Nonempty) :
    ∃ x : α, (∃ A∈family B,x∈A) ∧
      (family B).card≤2*(withBit (family B) x).card := by
  classical
  obtain ⟨C,hC,hcn,hmin⟩ := exists_minimal B hn
  have hb := minimal_core_balance B C hC hcn hmin
  obtain ⟨x,hx,hmax⟩ := C.exists_max_image (fun x=>(withBit (family B) x).card) hcn
  refine ⟨x,⟨C,mem_family.mpr hC,hx⟩,?_⟩
  have hs : (∑ y∈C,(withBit (family B) y).card)≤
      C.card*(withBit (family B) x).card := by
    calc
      _ ≤ ∑ y∈C,(withBit (family B) x).card := sum_le_sum (fun y hy=>hmax y hy)
      _ = _ := by simp
  have ht : C.card*(family B).card≤C.card*(2*(withBit (family B) x).card) := by
    calc
      _ ≤ 2*(∑ y∈C,(withBit (family B) y).card) := hb
      _ ≤ 2*(C.card*(withBit (family B) x).card) := Nat.mul_le_mul_left 2 hs
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left ht (card_pos.mpr hcn)

/-- Literal original formula (the nonempty-disjunction condition is stronger
than needed, and every vertex is then certainly in some valid row). -/
theorem original_gowers_question [Nonempty α] (B : α→Finset α)
    (hB : ∀ x,(B x).Nonempty) :
    ∃ x : α, (family B).card≤2*(withBit (family B) x).card := by
  classical
  have hvalid : Valid B (univ:Finset α) := by
    intro x _
    obtain ⟨y,hy⟩ := hB x
    exact ⟨y,mem_univ _,hy⟩
  obtain ⟨x,_,hx⟩ := gowers_one_disjunction B
    ⟨univ,hvalid,univ_nonempty⟩
  exact ⟨x,hx⟩

#print axioms gowers_one_disjunction
#print axioms original_gowers_question
#print axioms minimal_core_balance
end HornSingle
