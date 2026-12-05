module
public import SSBase
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

def pencil (F : Finset (Finset ℕ)) (a b : ℕ) :=
  F.filter (fun S => a∈S ∧ b∈S)

def core (G : Finset (Finset ℕ)) (a b : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun x => x=a ∨ x=b ∨ ∃ T∈G, T≠S ∧ x∈T)

theorem core_sub {G : Finset (Finset ℕ)} {a b : ℕ} {S : Finset ℕ} :
    core G a b S ⊆ S := filter_subset _ _

theorem mem_core_self_left {G : Finset (Finset ℕ)} {a b : ℕ} {S : Finset ℕ} (h : a∈S) :
    a∈core G a b S := mem_filter.mpr ⟨h,Or.inl rfl⟩

theorem mem_core_self_right {G : Finset (Finset ℕ)} {a b : ℕ} {S : Finset ℕ} (h : b∈S) :
    b∈core G a b S := mem_filter.mpr ⟨h,Or.inr (Or.inl rfl)⟩

theorem core_inter {G : Finset (Finset ℕ)} {S T : Finset ℕ} (a b : ℕ)
    (hS : S∈G) (hT : T∈G) (hne : S≠T) :
    core G a b S ∩ core G a b T = S∩T := by
  ext x
  constructor
  · intro hx
    exact mem_inter.mpr ⟨core_sub (mem_inter.mp hx).1,core_sub (mem_inter.mp hx).2⟩
  · intro hx
    obtain ⟨hxs,hxt⟩:=mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hxs,Or.inr (Or.inr ⟨T,hT,hne.symm,hxt⟩)⟩,
      mem_filter.mpr ⟨hxt,Or.inr (Or.inr ⟨S,hS,hne,hxs⟩)⟩⟩

theorem coreFamily_arith {n a b : ℕ} {G : Finset (Finset ℕ)}
    (hG : Erdos272.IsArithInterSet n G) :
    Erdos272.IsArithInterSet n (G.image (core G a b)) := by
  refine ⟨?_,?_⟩
  · intro X hX
    obtain ⟨S,hS,rfl⟩:=mem_image.mp hX
    exact mem_powerset.mpr (core_sub.trans (mem_powerset.mp (hG.1 hS)))
  · intro X hX Y hY hne
    obtain ⟨S,hS,rfl⟩:=mem_image.mp hX
    obtain ⟨T,hT,rfl⟩:=mem_image.mp hY
    have hST : S≠T := fun h=>hne (congrArg _ h)
    rw [core_inter a b hS hT hST]
    exact hG.2 hS hT hST

theorem core_triples {n a b : ℕ} {G : Finset (Finset ℕ)} {S : Finset ℕ}
    (hG : Erdos272.IsArithInterSet n G) (hS : S∈G) (hanchors : ∀ T∈G,a∈T ∧ b∈T) :
    AllTriplesCovered (core G a b S) a b := by
  intro z hz
  obtain ⟨haz,hbz⟩:=hanchors S hS
  have ha:=mem_core_self_left (G:=G) (b:=b) haz
  have hb:=mem_core_self_right (G:=G) (a:=a) hbz
  rcases (mem_filter.mp hz).2 with rfl|rfl|⟨T,hT,hTS,hzT⟩
  · exact trace_cover_repeated ha hb (Or.inl rfl)
  · exact trace_cover_repeated ha hb (Or.inr rfl)
  · obtain ⟨l,_,hl⟩:=hG.2 hS hT hTS.symm
    rw [←core_inter a b hS hT hTS.symm] at hl
    refine ⟨_,inter_subset_left,⟨l,hl⟩,?_⟩
    rw [core_inter a b hS hT hTS.symm]
    have hzS:=core_sub hz
    have ht:=hanchors T hT
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> exact mem_inter.mpr (by tauto)

theorem core_eq_of_crooked {n a b : ℕ} {G : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hG : Erdos272.IsArithInterSet n G) (hS : S∈G) (hT : T∈G)
    (hC : ¬ IsProg (core G a b S)) (he : core G a b S=core G a b T) : S=T := by
  by_contra hn
  obtain ⟨l,_,hl⟩:=hG.2 hS hT hn
  rw [←core_inter a b hS hT hn,←he,inter_self] at hl
  exact hC ⟨l,hl⟩

theorem tips_disjoint {a b : ℕ} {G : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hT : T∈G) (hST : S≠T) : Disjoint (S\core G a b S) (T\core G a b T) := by
  apply Finset.disjoint_left.mpr
  intro x hxS hxT
  exact (mem_sdiff.mp hxS).2 (mem_filter.mpr ⟨(mem_sdiff.mp hxS).1,
    Or.inr (Or.inr ⟨T,hT,hST.symm,(mem_sdiff.mp hxT).1⟩)⟩)

theorem tips_sum {n a b : ℕ} {G : Finset (Finset ℕ)} (hG : Erdos272.IsArithInterSet n G) :
    (∑ S ∈ G, (S\core G a b S).card) ≤ n := by
  classical
  have hu : G.biUnion (fun S => S\core G a b S) ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨S,hS,hxS⟩:=mem_biUnion.mp hx
    exact mem_powerset.mp (hG.1 hS) (mem_sdiff.mp hxS).1
  have he := Finset.card_biUnion (s:=G) (t:=fun S=>S\core G a b S)
    (fun S hS T hT hST=>tips_disjoint hT hST)
  have hc:=card_le_card hu
  rw [he] at hc
  simpa using hc

end SimonovitsSos
