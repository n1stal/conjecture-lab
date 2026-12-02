module
public import FaceModel
public import Mathlib.Tactic.NormNum
@[expose] public section
open Finset
namespace FSPrefix
variable {κ:Type} [Fintype κ] [DecidableEq κ] {a:κ→ℕ}

theorem indep_empty (hs:0<Fintype.card κ) :
    ClassIndep (∅:Finset (Ground a)) := by simp [ClassIndep,hs]

theorem indep_subset {I J:Finset (Ground a)} (hJ:ClassIndep J) (hIJ:I⊆J) :
    ClassIndep I :=
  ⟨(Finset.card_le_card hIJ).trans_lt hJ.1,card_image_of_injOn ((card_image_iff.mp hJ.2).mono hIJ)⟩

theorem indep_aug {I J:Finset (Ground a)} (hI:ClassIndep I) (hJ:ClassIndep J)
    (hc:I.card<J.card) : ∃ e∈J,e∉I ∧ ClassIndep (insert e I) := by
  have hlt:(I.image Sigma.fst).card<(J.image Sigma.fst).card:=by rw [hI.2,hJ.2]; exact hc
  obtain ⟨v,hvJ,hvI⟩:=exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨e,heJ,rfl⟩:=mem_image.mp hvJ
  have heI : e∉I :=fun h=>hvI (mem_image.mpr ⟨e,h,rfl⟩)
  refine ⟨e,heJ,heI,?_,?_⟩
  · rw [card_insert_of_notMem heI]; have :=hJ.1; omega
  · rw [image_insert,card_insert_of_notMem hvI,card_insert_of_notMem heI,hI.2]

noncomputable def truncPartition (a:κ→ℕ) (hs:0<Fintype.card κ) : Matroid (Ground a) :=
  (IndepMatroid.ofFinset Set.univ ClassIndep (indep_empty hs)
    (fun _ _=>indep_subset) (fun _ _=>indep_aug) (by intro; simp)).matroid

theorem truncPartition_model (a:κ→ℕ) (hs:0<Fintype.card κ) :
    IsTruncPartition (truncPartition a hs) := by
  intro I
  unfold truncPartition
  change (IndepMatroid.ofFinset Set.univ ClassIndep (indep_empty hs)
    (fun _ _=>indep_subset) (fun _ _=>indep_aug) (by intro; simp)).Indep (I:Set (Ground a)) ↔ ClassIndep I
  exact IndepMatroid.ofFinset_indep _ _ _ _ _ _

theorem baseCard {M:Matroid (Ground a)} (hM:IsTruncPartition M) (ha:∀ i,0<a i)
    {B:Finset (Ground a)} (hB:M.IsBase B) : B.card+1=Fintype.card κ := by
  have hI:ClassIndep B:=(hM B).mp hB.indep
  by_contra hne
  have hcard : B.card+1<Fintype.card κ := by have :=hI.1; omega
  have hlt:(B.image Sigma.fst).card<(univ:Finset κ).card:=by
    rw [hI.2,card_univ]; omega
  obtain ⟨i,_,hi⟩:=exists_mem_notMem_of_card_lt_card hlt
  let e:Ground a:=⟨i,⟨0,ha i⟩⟩
  have he:e∉B:=fun h=>hi (mem_image.mpr ⟨e,h,rfl⟩)
  have hI':ClassIndep (insert e B):=by
    refine ⟨?_,?_⟩
    · rwa [card_insert_of_notMem he]
    · rw [image_insert,card_insert_of_notMem (show e.1∉_ from hi),card_insert_of_notMem he,hI.2]
  have hMi: M.Indep (insert e (B:Set (Ground a))) := by
    simpa using (hM _).mpr hI'
  exact he (hB.mem_of_insert_indep hMi)

theorem base_of_card {M:Matroid (Ground a)} (hM:IsTruncPartition M)
    {B:Finset (Ground a)} (hc:B.card+1=Fintype.card κ)
    (hI:(B.image Sigma.fst).card=B.card) : M.IsBase B := by
  apply Matroid.Indep.isBase_of_forall_insert ((hM B).mpr ⟨by omega,hI⟩)
  intro e he h
  have hf:M.Indep (insert e B : Finset (Ground a)) := by simpa using h
  have hcard:=((hM _).mp hf).1
  rw [card_insert_of_notMem (fun hh=>he.2 hh)] at hcard
  omega

noncomputable def choiceSet (o:κ) (f:∀ i:κ,Fin (a i)) : Finset (Ground a) :=
  (univ.erase o).image (fun i=>⟨i,f i⟩)

theorem mem_choice (o:κ) (f:∀ i:κ,Fin (a i)) (e:Ground a) :
    e∈choiceSet o f ↔ ∃ _h:e.1≠o,e=⟨e.1,f e.1⟩ := by
  unfold choiceSet
  constructor
  · rintro h
    obtain ⟨i,hi,rfl⟩:=mem_image.mp h
    exact ⟨(mem_erase.mp hi).1,rfl⟩
  · rintro ⟨h,he⟩
    exact mem_image.mpr ⟨e.1,mem_erase.mpr ⟨h,mem_univ _⟩,he.symm⟩

theorem choice_card (o:κ) (f:∀ i:κ,Fin (a i)) :
    (choiceSet o f).card+1=Fintype.card κ := by
  unfold choiceSet
  rw [card_image_of_injective _ (fun _ _ h=>congrArg Sigma.fst h)]
  rw [card_erase_add_one (mem_univ o),card_univ]

theorem choice_image (o:κ) (f:∀ i:κ,Fin (a i)) :
    (choiceSet o f).image Sigma.fst=univ.erase o := by
  unfold choiceSet
  rw [image_image]
  change (univ.erase o).image id=univ.erase o
  simp

theorem choice_isBase {M:Matroid (Ground a)} (hM:IsTruncPartition M) (o:κ)
    (f:∀ i:κ,Fin (a i)) : M.IsBase (choiceSet o f) := by
  apply base_of_card hM (choice_card o f)
  rw [choice_image]
  unfold choiceSet
  rw [card_image_of_injective _ (fun _ _ h=>congrArg Sigma.fst h)]

theorem base_choice {M:Matroid (Ground a)} (hM:IsTruncPartition M) (ha:∀i,0<a i)
    {B:Finset (Ground a)} (hB:M.IsBase B) :
    ∃ o:κ,∃ f:∀i,Fin (a i),B=choiceSet o f := by
  classical
  have hcard:=baseCard hM ha hB
  have hI:ClassIndep B:=(hM _).mp hB.indep
  have hlt:(B.image Sigma.fst).card<(univ:Finset κ).card:=by
    rw [hI.2,card_univ]; omega
  obtain ⟨o,_,ho⟩:=exists_mem_notMem_of_card_lt_card hlt
  have himage:(B.image Sigma.fst)=univ.erase o := by
    apply eq_of_subset_of_card_le
    · intro i hi
      exact mem_erase.mpr ⟨fun h=>ho (h ▸ hi),mem_univ _⟩
    · rw [hI.2,card_erase_of_mem (mem_univ o),card_univ]
      omega
  have hchoose (i:κ) (hi:i≠o) : ∃ j:Fin (a i), (⟨i,j⟩:Ground a)∈B := by
    have hmem:i∈B.image Sigma.fst := by rw [himage]; exact mem_erase.mpr ⟨hi,mem_univ _⟩
    obtain ⟨e,he,hei⟩:=mem_image.mp hmem
    cases e with
    | mk k j =>
      dsimp at hei; subst k
      exact ⟨j,he⟩
  let f (i:κ):Fin (a i) := if hi:i≠o then Classical.choose (hchoose i hi) else ⟨0,ha i⟩
  refine ⟨o,f,?_⟩
  apply (eq_of_subset_of_card_le ?_ ?_).symm
  · intro e he
    obtain ⟨h,heq⟩:=(mem_choice o f e).mp he
    rw [heq]
    dsimp [f]
    simp only [dite_eq_left h]
    exact Classical.choose_spec (hchoose e.1 h)
  · have hc:=choice_card o f
    omega

end FSPrefix
