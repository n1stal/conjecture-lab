module
public import MarkedCount
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid MvPolynomial
noncomputable section
set_option linter.unusedSectionVars false

variable {E E':Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
variable {k h:ℕ}

def SparseRank (M:Matroid E) (r:ℕ)(H:Fin h→Finset E) : Prop :=
  ∀S:Finset E, rankN M S=if ∃i,S=H i then r-1 else min r S.card

def ValidProfile (r:ℕ) (p:Test k→ℕ×ℕ) : Prop :=
  ∀t, (p t).2=min r (p t).1 ∨ ((p t).1=r ∧ (p t).2=r-1)

def needMarked (r:ℕ)(p:Test k→ℕ×ℕ) : Finset (Test k) :=
  univ.filter (fun t=>(p t).2≠min r (p t).1)

def sizeOfProfile (p:Test k→ℕ×ℕ) : Test k→ℕ :=
  fun t=>(p t).1

theorem profile_valid (M:Matroid E)(r:ℕ)(H:Fin h→Finset E)
    (hd:SparseRank M r H)(hc:∀i,(H i).card=r)(A:Tuple E k) :
    ValidProfile r (genusProfile M A) := by
  intro t
  change rankN M (testSet A t)=min r (testSet A t).card ∨
    ((testSet A t).card=r ∧ rankN M (testSet A t)=r-1)
  rw [hd]
  split
  · rename_i h
    obtain ⟨i,hi⟩:=h
    exact Or.inr ⟨by rw [hi,hc],rfl⟩
  · exact Or.inl rfl

theorem profile_iff_event (M:Matroid E)(r:ℕ)(H:Fin h→Finset E)
    (hr : 0 < r)(hd:SparseRank M r H)(hc:∀i,(H i).card=r)
    (p:Test k→ℕ×ℕ)(hv:ValidProfile r p)(A:Tuple E k):
    genusProfile M A=p ↔ A∈eventFinset H (sizeOfProfile p) (needMarked r p) (univ \ needMarked r p) := by
  rw [mem_event]
  have heq(t:Test k):rankN M (testSet A t)=if marked H A t then r-1 else min r (testSet A t).card:=by
    by_cases hm:∃i,testSet A t=H i
    · rw [ite_eq_left (show marked H A t from hm)]
      simpa only [ite_eq_left hm] using hd (testSet A t)
    · rw [ite_eq_right (show ¬marked H A t from hm)]
      simpa only [ite_eq_right hm] using hd (testSet A t)
  have hcard(t:Test k)(hm:marked H A t):(testSet A t).card=r:=by
    obtain ⟨i,hi⟩:=hm; rw [hi,hc]
  have hmark(t:Test k):marked H A t ↔ rankN M (testSet A t)≠min r (testSet A t).card:=by
    rw [heq t]
    by_cases hm:marked H A t
    · rw [ite_eq_left hm,hcard t hm,min_self]; simp [hm,show r-1≠r by omega]
    · simp [hm]
  constructor
  · intro h
    have hsz:sizeProfile A=sizeOfProfile p:=by
      funext t
      exact congrArg Prod.fst (congrFun h t)
    have h₁(t:Test k): (p t).2=rankN M (testSet A t):=(congrArg Prod.snd (congrFun h t)).symm
    refine ⟨hsz,?_,?_⟩
    · intro t ht
      apply (hmark t).mpr
      have ht':(p t).2≠min r (p t).1:=by simpa [needMarked] using ht
      rw [←h₁ t,show (testSet A t).card=(p t).1 from congrFun hsz t]
      exact ht'
    · intro t ht hm
      have hn:(p t).2=min r (p t).1:=by simpa [needMarked] using ht
      have hh:rankN M (testSet A t)≠min r (testSet A t).card:=(hmark t).mp hm
      apply hh
      rw [←h₁ t,show (testSet A t).card=(p t).1 from congrFun hsz t]
      exact hn
  · rintro ⟨hsz,hyes,hno⟩
    funext t
    apply Prod.ext
    · exact congrFun hsz t
    · change rankN M (testSet A t)=(p t).2
      rw [heq t]
      by_cases hm:marked H A t
      · rw [ite_eq_left hm]
        have hneq:(p t).2≠min r (p t).1:=by
          intro hp
          apply hno t _ hm
          simp [needMarked,hp]
        rcases hv t with hv'|⟨_,hv'⟩
        · exact False.elim (hneq hv')
        · exact hv'.symm
      · rw [ite_eq_right hm,show (testSet A t).card=(p t).1 from congrFun hsz t]
        by_contra hh
        apply hm
        apply hyes t
        simp [needMarked,Ne.symm hh]

theorem profileCount_filter (M:Matroid E)(p:Test k→ℕ×ℕ) :
    profileCount M k p=(univ.filter (fun A:Tuple E k=>genusProfile M A=p)).card := by
  rw [profileCount,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem profileCount_eq_of_events (M:Matroid E)(M':Matroid E')(r:ℕ)
    (H:Fin h→Finset E)(H':Fin h→Finset E')(hr : 0 < r)
    (hd:SparseRank M r H)(hd':SparseRank M' r H')
    (hc:∀i,(H i).card=r)(hc':∀i,(H' i).card=r)
    (he:∀(s:Test k→ℕ)(J U:Finset (Test k)),eventCount H s J U=eventCount H' s J U)
    (p:Test k→ℕ×ℕ) : profileCount M k p=profileCount M' k p := by
  rw [profileCount_filter,profileCount_filter]
  by_cases hv:ValidProfile r p
  · have h₁:univ.filter (fun A:Tuple E k=>genusProfile M A=p) =
       eventFinset H (sizeOfProfile p) (needMarked r p) (univ \ needMarked r p):=by
      ext A
      simp only [mem_filter,mem_univ,true_and]
      exact profile_iff_event M r H hr hd hc p hv A
    have h₂:univ.filter (fun A:Tuple E' k=>genusProfile M' A=p) =
       eventFinset H' (sizeOfProfile p) (needMarked r p) (univ \ needMarked r p):=by
      ext A
      simp only [mem_filter,mem_univ,true_and]
      exact profile_iff_event M' r H' hr hd' hc' p hv A
    rw [h₁,h₂]
    exact he _ _ _
  · have h₁:(univ.filter (fun A:Tuple E k=>genusProfile M A=p))=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      simp only [mem_filter,mem_univ,true_and] at hA
      exact hv (hA ▸ profile_valid M r H hd hc A)
    have h₂:(univ.filter (fun A:Tuple E' k=>genusProfile M' A=p))=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      simp only [mem_filter,mem_univ,true_and] at hA
      exact hv (hA ▸ profile_valid M' r H' hd' hc' A)
    simp [h₁,h₂]

def profileWeight (r:ℕ)(p:Test k→ℕ×ℕ) : MvPolynomial (Test k×Bool) ℤ :=
  ∏t:Test k,(X (t,false)-1)^(r-(p t).2)*(X (t,true)-1)^((p t).1-(p t).2)

theorem genus_eq_of_profileCount (M:Matroid E)(M':Matroid E')(r:ℕ)
    (hr:M.eRank.toNat=r)(hr':M'.eRank.toNat=r)
    (he:∀p:Test k→ℕ×ℕ,profileCount M k p=profileCount M' k p) :
    genusTutte M k=genusTutte M' k := by
  let f:Tuple E k→(Test k→ℕ×ℕ):=genusProfile M
  let g:Tuple E' k→(Test k→ℕ×ℕ):=genusProfile M'
  let P:=univ.image f∪univ.image g
  change (∑A:Tuple E k,profileWeight M.eRank.toNat (f A))=∑A:Tuple E' k,profileWeight M'.eRank.toNat (g A)
  rw [hr,hr']
  have hf:∀A∈(univ:Finset (Tuple E k)),f A∈P:=fun A hA=>mem_union_left _ (mem_image_of_mem f hA)
  have hg:∀A∈(univ:Finset (Tuple E' k)),g A∈P:=fun A hA=>mem_union_right _ (mem_image_of_mem g hA)
  rw [←sum_fiberwise_of_maps_to hf (fun A=>profileWeight r (f A)),
      ←sum_fiberwise_of_maps_to hg (fun A=>profileWeight r (g A))]
  apply sum_congr rfl
  intro p _
  have h₁:(∑A∈univ.filter (fun A:Tuple E k=>f A=p),profileWeight r (f A))=
      (univ.filter (fun A:Tuple E k=>f A=p)).card • profileWeight r p:=by
    rw [←sum_const]; apply sum_congr rfl
    intro A hA; rw [(mem_filter.mp hA).2]
  have h₂:(∑A∈univ.filter (fun A:Tuple E' k=>g A=p),profileWeight r (g A))=
      (univ.filter (fun A:Tuple E' k=>g A=p)).card • profileWeight r p:=by
    rw [←sum_const]; apply sum_congr rfl
    intro A hA; rw [(mem_filter.mp hA).2]
  rw [h₁,h₂]
  change ((univ.filter (fun A:Tuple E k=>genusProfile M A=p)).card:ℕ) • profileWeight r p =
      ((univ.filter (fun A:Tuple E' k=>genusProfile M' A=p)).card:ℕ) • profileWeight r p
  rw [←profileCount_filter,←profileCount_filter,he]

end
end GenusTutteStep
