module
public import SSCartesianBase
@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

private lemma supp_mono {n:ℕ} {G H:Graph n} (hg:G⊆H) : osupp G⊆osupp H := by
  intro x hx
  rcases mem_union.mp hx with hh|hh
  · obtain ⟨e,he,rfl⟩:=mem_image.mp hh
    exact osupp_fst (hg he)
  · obtain ⟨e,he,rfl⟩:=mem_image.mp hh
    exact osupp_snd (hg he)

lemma mem_cycleRow_supp {q:ℕ} {T:Finset (Fin (cycleSlots q))} {v:Vtx (cycleHost q)} :
    v∈osupp (cycleRow T) ↔ ∃ a∈activeAtoms T,v∈osupp (hostAtom q a) := by
  constructor
  · intro hv
    obtain ⟨w,hw⟩:=(osupp_iff_adj (cycleRow_valid T) v).mp hv
    obtain ⟨a,ha,he⟩:=mem_biUnion.mp hw.2
    exact ⟨a,ha,(osupp_iff_adj (hostAtom_cycle q a).valid v).mpr ⟨w,hw.1,he⟩⟩
  · rintro ⟨a,ha,hv⟩
    exact supp_mono (hostAtom_subset_row ha) hv

lemma cycleRow_supp_inter {q:ℕ} (T U:Finset (Fin (cycleSlots q))) :
    osupp (cycleRow T∩cycleRow U)=osupp (cycleRow T)∩osupp (cycleRow U) := by
  rw [cycleRow_inter]
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha,hva⟩:=mem_cycleRow_supp.mp hv
    have hact:=mem_activeAtoms.mp ha
    have hT:a∈activeAtoms T := by
      apply mem_activeAtoms.mpr
      exact hact.elim Or.inl (fun h=>Or.inr (mem_inter.mp h).1)
    have hU:a∈activeAtoms U := by
      apply mem_activeAtoms.mpr
      exact hact.elim Or.inl (fun h=>Or.inr (mem_inter.mp h).2)
    exact mem_inter.mpr ⟨mem_cycleRow_supp.mpr ⟨a,hT,hva⟩,mem_cycleRow_supp.mpr ⟨a,hU,hva⟩⟩
  · intro hv
    obtain ⟨a,ha,hva⟩:=mem_cycleRow_supp.mp (mem_inter.mp hv).1
    obtain ⟨b,hb,hvb⟩:=mem_cycleRow_supp.mp (mem_inter.mp hv).2
    have hab:a=b := by
      by_contra hn
      exact Finset.disjoint_left.mp (hostAtom_disjoint hn) hva hvb
    subst b
    refine mem_cycleRow_supp.mpr ⟨a,mem_activeAtoms.mpr ?_,hva⟩
    have hh:=mem_activeAtoms.mp ha
    have hh':=mem_activeAtoms.mp hb
    simp only [mem_inter]
    tauto

lemma prism_inter {m n:ℕ} (f:(Vtx m×Fin 2)↪Vtx n) (G H:Graph m)
    (hs : osupp (G∩H)=osupp G∩osupp H) :
    prism f G∩prism f H=prism f (G∩H) := by
  apply graph_eq_of_adj (valid_inter (prism_valid _ _)) (prism_valid _ _)
  intro x y
  rw [adj_inter]
  have hrel (a b:Vtx m×Fin 2) :
      prismRel (G∩H) a b ↔ prismRel G a b ∧ prismRel H a b := by
    simp only [prismRel,adj_inter,hs,mem_inter]
    constructor
    · rintro (⟨⟨hg,hh⟩,he⟩ | ⟨he,⟨hg,hh⟩,hne⟩)
      · exact ⟨Or.inl ⟨hg,he⟩,Or.inl ⟨hh,he⟩⟩
      · exact ⟨Or.inr ⟨he,hg,hne⟩,Or.inr ⟨he,hh,hne⟩⟩
    · rintro ⟨hg,hh⟩
      rcases hg with ⟨hga,hgb⟩|⟨hga,hgb,hgc⟩ <;> rcases hh with ⟨hha,hhb⟩|⟨hha,hhb,hhc⟩
      · exact Or.inl ⟨⟨hga,hha⟩,hgb⟩
      · exact (hhc hgb).elim
      · exact (hgc hhb).elim
      · exact Or.inr ⟨hga,⟨hgb,hhb⟩,hgc⟩
  constructor
  · rintro ⟨hg,hh⟩
    obtain ⟨a,b,rfl,rfl,hr⟩:=(prism_embedded f G x y).mp hg
    apply (embedded_adj (prism_embedded _ _) a b).mpr
    exact (hrel _ _).mpr ⟨hr,(embedded_adj (prism_embedded f H) a b).mp hh⟩
  · intro hi
    obtain ⟨a,b,rfl,rfl,hr⟩:=(prism_embedded f (G∩H) x y).mp hi
    have hu:=(hrel a b).mp hr
    exact ⟨(embedded_adj (prism_embedded _ _) a b).mpr hu.1,
      (embedded_adj (prism_embedded _ _) a b).mpr hu.2⟩

end SSGraphIntersections.UnionCounterexample
