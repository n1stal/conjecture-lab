module
public import VectorRado
public import MatroidBridge
@[expose] public section
namespace DeterminantalKneser
open Finset Set Submodule Module
noncomputable section
set_option linter.unusedSectionVars false
variable {K E J:Type*} [Field K] [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J] {r:ℕ}

abbrev Slot (a:J→ℕ):=Σ j:J,Fin (a j)

lemma slot_subset_card (a:J→ℕ)(S:Finset (Slot a)):
    S.card≤∑ j∈S.image Sigma.fst,a j:=by
  classical
  let L:=S.image Sigma.fst
  let B:Finset (Slot a):=univ.filter fun p=>p.1∈L
  have hSB:S⊆B:=by
    intro p hp
    exact Finset.mem_filter.mpr ⟨mem_univ _,Finset.mem_image_of_mem _ hp⟩
  let e:(↑B:Set (Slot a))≃Σj:(↑L:Set J),Fin (a j.val):={
    toFun:=fun p=>⟨⟨p.val.1,(Finset.mem_filter.mp p.property).2⟩,p.val.2⟩
    invFun:=fun p=>⟨⟨p.1.val,p.2⟩,Finset.mem_filter.mpr ⟨mem_univ _,p.1.property⟩⟩
    left_inv:=by intro p;rfl
    right_inv:=by intro p;rfl}
  have hc:=Fintype.card_congr e
  have hbc:Fintype.card (↑B:Set (Slot a))=B.card:=by simp
  rw [hbc,Fintype.card_sigma] at hc
  simp only [Fintype.card_fin] at hc
  calc
    S.card≤B.card:=Finset.card_le_card hSB
    _=∑ j∈L,a j:=by rw [hc];exact Finset.sum_attach L a

lemma slot_fiber_card (a:J→ℕ)(j:J):
    ((univ:Finset (Slot a)).filter fun p=>p.1=j).card=a j:=by
  classical
  let e:Fin (a j)≃{p:Slot a//p.1=j}:={
    toFun:=fun i=>⟨⟨j,i⟩,rfl⟩
    invFun:=fun p=>p.property ▸ p.val.2
    left_inv:=by intro p;rfl
    right_inv:=by rintro ⟨⟨k,i⟩,h⟩;change k=j at h;subst k;rfl}
  have hc:=Fintype.card_congr e
  simpa only [Fintype.card_fin,Fintype.card_subtype] using hc.symm

lemma slot_option_span (a:J→ℕ)(w:E→J)(v:E→Fin r→K)(S:Finset (Slot a)):
    Rado.optionSpan (K:=K) v (fun p:Slot a=>univ.filter fun e=>w e=p.1) S=
      span K (v '' {e:E|w e∈S.image Sigma.fst}):=by
  classical
  apply le_antisymm
  · unfold Rado.optionSpan
    apply Finset.sup_le
    intro p hp
    apply span_mono
    rintro _ ⟨e,he,rfl⟩
    refine ⟨e,?_,rfl⟩
    change w e∈S.image Sigma.fst
    have h:= (Finset.mem_filter.mp he).2
    rw [h]
    exact Finset.mem_image_of_mem _ hp
  · apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    obtain ⟨p,hp,hw⟩:=Finset.mem_image.mp he
    exact Rado.optionSpan_mem v (fun p:Slot a=>univ.filter fun e=>w e=p.1) S hp
      (Finset.mem_filter.mpr ⟨mem_univ _,hw.symm⟩)

theorem rado_partition (M:Matroid E)(v:E→Fin r→K)(h:MatrixRepresents M v)
    (_hV:span K (range v)=⊤)(w:E→J)(a:J→ℕ)
    (ha:∑ j,a j=M.eRank.toNat)
    (hHall:∀ I:Finset J,∑ j∈I,a j≤(M.eRk {e:E|w e∈I}).toNat):
    ∃ B:Finset E,M.IsBase (B:Set E)∧∀ j,(B.filter (fun e=>w e=j)).card=a j:=by
  classical
  let A:Slot a→Finset E:=fun p=>univ.filter fun e=>w e=p.1
  have hA:Rado.Hall (K:=K) v A:=by
    intro S
    rw [show Rado.optionSpan (K:=K) v A S=span K (v '' {e:E|w e∈S.image Sigma.fst})
      from slot_option_span a w v S]
    rw [←rank_eq_span M v h]
    exact (slot_subset_card a S).trans (hHall (S.image Sigma.fst))
  obtain ⟨f,hf,hi⟩:=Rado.vector_rado v A hA
  have hfi:Function.Injective f:=fun p q he=>hi.injective (congrArg v he)
  have hw:∀p:Slot a,w (f p)=p.1:=fun p=>(Finset.mem_filter.mp (hf p)).2
  let B:Finset E:=univ.image f
  have hcard:B.card=M.eRank.toNat:=by
    rw [Finset.card_image_of_injective _ hfi,Finset.card_univ,Fintype.card_sigma]
    simpa only [Fintype.card_fin] using ha
  have hBrange:(B:Set E)=range f:=by ext; simp [B]
  have hInd:M.Indep (B:Set E):=by
    apply (h.2 _).mpr
    rw [hBrange]
    let e:=Equiv.ofInjective f hfi
    have hh:LinearIndependent K ((fun j:range f=>v j)∘e):=hi
    exact (linearIndependent_equiv e).mp hh
  have hrank:M.eRank=(M.eRank.toNat:ℕ∞):=by
    symm
    exact ENat.natCast_toNat ((M.eRank_ne_top_iff).mpr inferInstance)
  have hBase:M.IsBase (B:Set E):=hInd.isBase_of_eRk_ge (Set.toFinite _) (by
    rw [hInd.eRk_eq_encard,hrank,Set.encard_coe_eq_coe_finsetCard,hcard])
  refine ⟨B,hBase,?_⟩
  intro j
  have he:(B.filter fun e=>w e=j)=((univ:Finset (Slot a)).filter fun p=>p.1=j).image f:=by
    ext e
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,B]
    constructor
    · rintro ⟨⟨p,rfl⟩,hp⟩
      exact ⟨p,by rwa [hw] at hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,rfl⟩,by rw [hw,hp]⟩
  rw [he,Finset.card_image_of_injective _ hfi,slot_fiber_card]

#print axioms rado_partition
end
end DeterminantalKneser
