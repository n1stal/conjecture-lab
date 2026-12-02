module
public import Matroid
public import Mathlib.Combinatorics.Matroid.Rank.ENat
@[expose] public section
open Finset
namespace FSPrefix
noncomputable section
variable {κ:Type} [Fintype κ] [DecidableEq κ] {a:κ→ℕ}

theorem trunc_ground {M:Matroid (Ground a)} (hM:IsTruncPartition M)
    (hκ:2≤Fintype.card κ): M.E=Set.univ := by
  apply Set.eq_univ_of_forall
  intro e
  have hI:ClassIndep ({e}:Finset (Ground a)):=by
    simp [ClassIndep]; omega
  have hi: M.Indep (({e}:Finset (Ground a)):Set (Ground a)):=(hM _).mpr hI
  exact hi.subset_ground (by simp)

theorem trunc_rank {M:Matroid (Ground a)} (hM:IsTruncPartition M) (ha:∀ i,0<a i)
    (hκ:0<Fintype.card κ): M.eRank=(Fintype.card κ-1:ℕ) := by
  let o:κ:=Classical.choice (Fintype.card_pos_iff.mp hκ)
  let f:∀i,Fin (a i):=fun i=>⟨0,ha i⟩
  have hB:=choice_isBase hM o f
  rw [←hB.encard_eq_eRank]
  simp only [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (show (choiceSet o f).card=Fintype.card κ-1 by have:=choice_card o f; omega)

theorem trunc_pairExchange {M:Matroid (Ground a)} (hM:IsTruncPartition M) (ha:∀i,0<a i)
    (hκ:2≤Fintype.card κ):PairExchange M := by
  classical
  intro e f hef
  have ho : ∃ o:κ,e.1≠o ∧ (e.1=f.1 ∨ f.1=o) := by
    by_cases h:e.1=f.1
    · have hcard:({e.1}:Finset κ).card<(univ:Finset κ).card:=by simp;omega
      obtain ⟨o,_,hh⟩:=exists_mem_notMem_of_card_lt_card hcard
      exact ⟨o,by simpa [eq_comm] using hh,Or.inl h⟩
    · exact ⟨f.1,h,Or.inr rfl⟩
  obtain ⟨o,heo,hof⟩:=ho
  let g (i:κ):Fin (a i):=if h:e.1=i then h ▸ e.2 else ⟨0,ha i⟩
  let B:=choiceSet o g
  have he:e∈B:=by
    apply (mem_choice o g e).mpr
    refine ⟨heo,?_⟩
    cases e
    simp [g]
  have hbase:M.IsBase B:=choice_isBase hM o g
  have hinj:Set.InjOn (fun x:Ground a=>x.1) (B:Set (Ground a)):=
    card_image_iff.mp ((hM B).mp hbase.indep).2
  have hNo : ∀ x∈B.erase e,x.1≠f.1 := by
    intro x hx hxf
    have hxB:= (mem_erase.mp hx).2
    rcases hof with heq|hfo
    · exact (mem_erase.mp hx).1 (hinj hxB he (hxf.trans heq.symm))
    · have himg:x.1∈B.image Sigma.fst:=mem_image_of_mem _ hxB
      rw [choice_image o g] at himg
      exact (mem_erase.mp himg).1 (hxf.trans hfo)
  have hf:f∉B:=by
    intro hf
    have hfe:f≠e:=Ne.symm hef
    exact hNo f (mem_erase.mpr ⟨hfe,hf⟩) rfl
  refine ⟨B,he,hf,hbase,?_⟩
  have hfE:f∉B.erase e:=fun h=>hf (mem_erase.mp h).2
  have hcard:(insert f (B.erase e)).card=B.card:=by
    rw [card_insert_of_notMem hfE,card_erase_add_one he]
  have hIB:ClassIndep (B.erase e):=indep_subset ((hM B).mp hbase.indep) (erase_subset _ _)
  have hnot:f.1∉(B.erase e).image Sigma.fst:=by
    rintro h
    obtain ⟨x,hx,hxf⟩:=mem_image.mp h
    exact hNo x hx hxf
  rw [←Finset.coe_insert]
  apply base_of_card hM
  · rw [hcard]
    exact choice_card o g
  · rw [image_insert,card_insert_of_notMem hnot,card_insert_of_notMem hfE,hIB.2]

omit [DecidableEq κ] in theorem ground_card (a:κ→ℕ) : Fintype.card (Ground a)=∑i,a i := by
  rw [Fintype.card_sigma]
  simp

#print axioms trunc_pairExchange
#print axioms trunc_rank
end
end FSPrefix
