module
public import GenusModel
@[expose] public section
namespace GenusTutteStep
open Classical Finset
noncomputable section

variable {E E':Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
variable {k h:ℕ}

def marked (H:Fin h→Finset E) (A:Tuple E k) (t:Test k) : Prop :=
  ∃i:Fin h, testSet A t=H i

def eventFinset (H:Fin h→Finset E) (s:Test k→ℕ) (J U:Finset (Test k)) : Finset (Tuple E k) :=
  univ.filter (fun A=>sizeProfile A=s ∧ (∀t∈J,marked H A t) ∧ (∀t∈U,¬marked H A t))

def eventCount (H:Fin h→Finset E) (s:Test k→ℕ) (J U:Finset (Test k)) : ℕ :=
  (eventFinset H s J U).card

def assignedFinset (H:Fin h→Finset E) (s:Test k→ℕ) (J:Finset (Test k)) (f:J→Fin h) : Finset (Tuple E k) :=
  univ.filter (fun A=>sizeProfile A=s ∧ ∀t:J, testSet A t.val=H (f t))

def assignedCount (H:Fin h→Finset E) (s:Test k→ℕ) (J:Finset (Test k)) (f:J→Fin h) : ℕ :=
  (assignedFinset H s J f).card

theorem mem_event (H:Fin h→Finset E) (s:Test k→ℕ) (J U:Finset (Test k)) (A:Tuple E k) :
    A∈eventFinset H s J U ↔ sizeProfile A=s ∧ (∀t∈J,marked H A t) ∧ (∀t∈U,¬marked H A t) := by
  simp [eventFinset]

theorem mem_assigned (H:Fin h→Finset E) (s:Test k→ℕ) (J:Finset (Test k)) (f:J→Fin h) (A:Tuple E k) :
    A∈assignedFinset H s J f ↔ sizeProfile A=s ∧ ∀t:J,testSet A t.val=H (f t) := by
  simp [assignedFinset]

theorem event_sum_assigned (H:Fin h→Finset E) (hinj:Function.Injective H) (hh:0<h)
    (s:Test k→ℕ) (J:Finset (Test k)) :
    eventCount H s J ∅=∑ f:J→Fin h,assignedCount H s J f := by
  let L:Tuple E k→(J→Fin h) := fun A t=>if ht:marked H A t.val then Classical.choose ht else ⟨0,hh⟩
  have hL (A:Tuple E k) (t:J) (ht:marked H A t.val):testSet A t.val=H (L A t) := by
    change testSet A t.val=H (if ht':marked H A t.val then Classical.choose ht' else ⟨0,hh⟩)
    rw [dite_eq_left ht]
    exact Classical.choose_spec ht
  have hfib (f:J→Fin h) : (eventFinset H s J ∅).filter (fun A=>L A=f)=assignedFinset H s J f := by
    ext A
    rw [mem_filter,mem_event,mem_assigned]
    constructor
    · rintro ⟨⟨hs,hJ,_⟩,hf⟩
      exact ⟨hs,fun t=>by rw [←hf]; exact hL A t (hJ t.val t.property)⟩
    · rintro ⟨hs,hf⟩
      have hmark(t:J):marked H A t.val:=⟨f t,hf t⟩
      refine ⟨⟨hs,fun t ht=>hmark ⟨t,ht⟩,by simp⟩,?_⟩
      funext t
      exact hinj ((hL A t (hmark t)).symm.trans (hf t))
  have hs:=Finset.sum_card_fiberwise_eq_card_filter (eventFinset H s J ∅) (univ:Finset (J→Fin h)) L
  simpa [eventCount,assignedCount,hfib] using hs.symm

theorem event_recurrence (H:Fin h→Finset E) (s:Test k→ℕ) (J U:Finset (Test k)) (t:Test k) :
    eventCount H s J (insert t U)+eventCount H s (insert t J) U=eventCount H s J U := by
  have hyes:(eventFinset H s J U).filter (fun A=>marked H A t)=eventFinset H s (insert t J) U := by
    ext A
    simp only [mem_filter,mem_event,mem_insert,forall_eq_or_imp]
    tauto
  have hno:(eventFinset H s J U).filter (fun A=>¬marked H A t)=eventFinset H s J (insert t U) := by
    ext A
    simp only [mem_filter,mem_event,mem_insert,forall_eq_or_imp]
    tauto
  simpa only [eventCount,hyes,hno,add_comm] using
    (card_filter_add_card_filter_not (s:=eventFinset H s J U) (fun A=>marked H A t))

theorem event_all_eq (H:Fin h→Finset E) (H':Fin h→Finset E') (s:Test k→ℕ)
    (hpos:∀J,eventCount H s J ∅=eventCount H' s J ∅) :
    ∀J U,eventCount H s J U=eventCount H' s J U := by
  intro J U
  induction U using Finset.induction_on generalizing J with
  | empty => exact hpos J
  | @insert t U ht ih =>
    have h1:=event_recurrence H s J U t
    have h2:=event_recurrence H' s J U t
    have h3:=ih J
    have h4:=ih (insert t J)
    omega

theorem all_events_eq_of_assigned (H:Fin h→Finset E) (H':Fin h→Finset E')
    (hh:0<h)(hi:Function.Injective H)(hi':Function.Injective H')
    (ha:∀(s:Test k→ℕ)(J:Finset (Test k))(f:J→Fin h),
      assignedCount H s J f=assignedCount H' s J f) :
    ∀ (s:Test k→ℕ)(J U:Finset (Test k)),eventCount H s J U=eventCount H' s J U := by
  intro s
  apply event_all_eq H H' s
  intro J
  rw [event_sum_assigned H hi hh,event_sum_assigned H' hi' hh]
  exact Finset.sum_congr rfl (fun f _=>ha s J f)

end
end GenusTutteStep
