module
public import ParityFamily
@[expose] public section
namespace GenusTutteStep
open Finset

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem no_two_parity_surj : ∀ (p:Bool)(T:Fin 3→Test 2),
    ¬∀ w:Fin 3→Bool,parityBit w=p→∃ x:Fin 2→Bool,boolOutputs T x=w := by decide

noncomputable section
open Classical
variable {h L k:ℕ}

theorem parity_assigned_proper (aug:Bool)(s:Test k→ℕ)(J:Finset (Test k))(f:J→Fin h)
    (hn:¬Function.Surjective f) :
    assignedCount (parityH h L aug false) s J f=assignedCount (parityH h L aug true) s J f := by
  have hh:∃j:Fin h,∀t:J,f t≠j:=by
    by_contra he
    apply hn
    intro j
    by_contra h'
    exact he ⟨j,fun t ht=>h' ⟨t,ht⟩⟩
  obtain ⟨j,hj⟩:=hh
  obtain ⟨e,he⟩:=proper_relabel (L:=L) aug j
  exact assigned_relabel _ _ s J f e (fun t=>he (f t) (hj t))

theorem parity_assigned_aug (hL:0<L) (r p:ℕ)(hp:p<r)
    (hc:∀i,(parityH h L true false i).card=r)(hc':∀i,(parityH h L true true i).card=r)
    (hi:∀i j,i≠j→(parityH h L true false i∩parityH h L true false j).card=p)
    (hi':∀i j,i≠j→(parityH h L true true i∩parityH h L true true j).card=p)
    (s:Test h→ℕ)(J:Finset (Test h))(f:J→Fin h) :
    assignedCount (parityH h L true false) s J f=assignedCount (parityH h L true true) s J f := by
  by_cases hf:Function.Surjective f
  · have hinj:Function.Injective (parityH h L true false):=by
      intro i j hh
      by_contra hn
      have ht:=hi i j hn
      rw [hh,inter_self,hc] at ht
      omega
    have hinj':Function.Injective (parityH h L true true):=by
      intro i j hh
      by_contra hn
      have ht:=hi' i j hn
      rw [hh,inter_self,hc'] at ht
      omega
    exact assigned_full_eq _ _ r p hp hc hc' hi hi' hinj hinj' (parity_allPatterns hL false)
      (parity_allPatterns hL true) s J f hf
  · exact parity_assigned_proper _ s J f hf

theorem parity_pure_assigned_empty (hL:0<L)(p:Bool)(s:Test 2→ℕ)
    (J:Finset (Test 2))(f:J→Fin 3)(hf:Function.Surjective f) :
    assignedFinset (parityH 3 L false p) s J f=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro A hA
  let H:=parityH 3 L false p
  let t:Fin 3→J:=fun i=>Classical.choose (hf i)
  have ht(i:Fin 3):f (t i)=i:=Classical.choose_spec (hf i)
  let T:Fin 3→Test 2:=fun i=>(t i).val
  have hTest(i:Fin 3):testSet A (T i)=H i:=by
    have h:=(mem_assigned H s J f A).mp hA
    change testSet A (t i).val=H i
    rw [h.2,ht]
  apply no_two_parity_surj p T
  intro w hw
  obtain ⟨a,ha⟩:=parity_word_realized (h:=3) (L:=L) (aug:=false) (p:=p) hL w (Or.inr hw)
  refine ⟨fun j=>decide (a∈A j),?_⟩
  funext i
  have he:=mem_testSet A (T i) a
  rw [hTest i] at he
  change testBool (fun j=>decide (a∈A j)) (T i)=w i
  have hmem: a∈H i ↔ w i=true:=by simp [H,ha]
  rcases hwi:w i with -|-
  · have hnot:¬a∈H i:=by simp [hmem,hwi]
    cases ht:testBool (fun j=>decide (a∈A j)) (T i)
    · rfl
    · exact False.elim (hnot (he.mpr ht))
  · exact he.mp (hmem.mpr hwi)

theorem parity_assigned_pure_two (hL:0<L)(s:Test 2→ℕ)(J:Finset (Test 2))(f:J→Fin 3) :
    assignedCount (parityH 3 L false false) s J f=assignedCount (parityH 3 L false true) s J f := by
  by_cases hf:Function.Surjective f
  · simp [assignedCount,parity_pure_assigned_empty hL false s J f hf,
      parity_pure_assigned_empty hL true s J f hf]
  · exact parity_assigned_proper false s J f hf

end
end GenusTutteStep
