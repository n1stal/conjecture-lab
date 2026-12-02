module
public import QCWeightComp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
@[expose] public section
open Finset
namespace QC
set_option linter.unusedSectionVars false
variable {S E M:Type*} [DecidableEq E] [AddCommMonoid M]

theorem sum_fibre_rejected (ok:S→E→Bool) (step:S→E→S) (s:S) (es:List E)
    (hn:es.Nodup) (B:Finset E) (hb:accepted ok step s es B=B) (F:Finset E→M) :
    ∑ A ∈ es.toFinset.powerset.filter (fun A => accepted ok step s es A=B), F A =
      ∑ X ∈ (rejected ok step s es B).powerset, F (B∪X) := by
  classical
  have hB : B⊆es.toFinset := hb ▸ accepted_subset_list ok step s es B
  have hR : rejected ok step s es B⊆es.toFinset := rejected_subset_list ok step s es B
  have hd : Disjoint (rejected ok step s es B) B := rejected_disjoint ok step s es B
  refine sum_bij' (fun A _=>A\B) (fun X _=>B∪X) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAs,hf⟩:=mem_filter.mp hA
    exact mem_powerset.mpr ((fibre_iff ok step s es A B hn (mem_powerset.mp hAs) hb).mp hf).2
  · intro X hX
    have hXsub:=mem_powerset.mp hX
    have hsub:B∪X⊆es.toFinset := union_subset hB (hXsub.trans hR)
    refine mem_filter.mpr ⟨mem_powerset.mpr hsub,?_⟩
    apply (fibre_iff ok step s es (B∪X) B hn hsub hb).mpr
    refine ⟨subset_union_left,?_⟩
    intro e he
    rcases mem_union.mp (mem_sdiff.mp he).1 with h|h
    · exact ((mem_sdiff.mp he).2 h).elim
    · exact hXsub h
  · intro A hA
    obtain ⟨hAs,hf⟩:=mem_filter.mp hA
    have hsub:=((fibre_iff ok step s es A B hn (mem_powerset.mp hAs) hb).mp hf).1
    ext e
    simp only [mem_union,mem_sdiff]
    constructor
    · exact fun h=>h.elim (fun he=>hsub he) And.left
    · intro he
      by_cases hb:e∈B
      · exact Or.inl hb
      · exact Or.inr ⟨he,hb⟩
  · intro X hX
    ext e
    simp only [mem_sdiff,mem_union]
    constructor
    · intro h;exact h.1.resolve_left h.2
    · intro hx
      exact ⟨Or.inr hx,fun hb' => disjoint_left.mp hd ((mem_powerset.mp hX) hx) hb'⟩
  · intro A hA
    obtain ⟨hAs,hf⟩:=mem_filter.mp hA
    have hsub:=((fibre_iff ok step s es A B hn (mem_powerset.mp hAs) hb).mp hf).1
    congr 1
    symm
    ext e
    simp only [mem_union,mem_sdiff]
    constructor
    · exact fun h=>h.elim (fun he=>hsub he) And.left
    · intro he
      by_cases hb:e∈B
      · exact Or.inl hb
      · exact Or.inr ⟨he,hb⟩

theorem sum_powerset_disjoint_split (s t:Finset E) (hd:Disjoint s t) (F:Finset E→M) :
    ∑ X∈(s∪t).powerset,F X = ∑ C∈s.powerset,∑ R∈t.powerset,F (C∪R) := by
  rw [←sum_product (f:=fun p:Finset E×Finset E=>F (p.1∪p.2))]
  refine sum_bij' (fun X _=>(X∩s,X∩t)) (fun p _=>p.1∪p.2) ?_ ?_ ?_ ?_ ?_
  · intro X _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp (mem_product.mp hp).1)
      (mem_powerset.mp (mem_product.mp hp).2))
  · intro X hX
    ext e
    simp only [mem_union,mem_inter]
    constructor
    · intro h;exact h.elim And.left And.left
    · intro h
      rcases mem_union.mp ((mem_powerset.mp hX) h) with hs|ht
      · exact Or.inl ⟨h,hs⟩
      · exact Or.inr ⟨h,ht⟩
  · rintro ⟨C,R⟩ hp
    obtain ⟨hc,hr⟩:=mem_product.mp hp
    have hCs:=mem_powerset.mp hc
    have hRt:=mem_powerset.mp hr
    apply Prod.ext
    · ext e
      simp only [mem_inter,mem_union]
      constructor
      · rintro ⟨h,hes⟩
        exact h.resolve_right (fun hh=>disjoint_left.mp hd hes (hRt hh))
      · exact fun h=>⟨Or.inl h,hCs h⟩
    · ext e
      simp only [mem_inter,mem_union]
      constructor
      · rintro ⟨h,het⟩
        exact h.resolve_left (fun hh=>disjoint_left.mp hd (hCs hh) het)
      · exact fun h=>⟨Or.inr h,hRt h⟩
  · intro X hX
    congr 1
    ext e
    simp only [mem_union,mem_inter]
    constructor
    · intro he
      rcases mem_union.mp ((mem_powerset.mp hX) he) with hs|ht
      · exact Or.inl ⟨he,hs⟩
      · exact Or.inr ⟨he,ht⟩
    · intro h;exact h.elim And.left And.left

end QC
