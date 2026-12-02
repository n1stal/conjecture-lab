module
public import BoolTests
public import Relabel
@[expose] public section
namespace GenusTutteStep
open Classical Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {E E':Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
variable {k h:ℕ}

def allPatterns (H:Fin h→Finset E) : Prop :=
  ∀ x:Fin h→Bool,∃ a:E,∀ i,decide (a∈H i)=x i

theorem assigned_outputs_surj (H:Fin h→Finset E) (hp:allPatterns H)
    (A:Tuple E k) (T:Fin h→Test k) (ht:∀i,testSet A (T i)=H i) :
    Function.Surjective (boolOutputs T) := by
  intro x
  obtain ⟨a,ha⟩:=hp x
  refine ⟨fun i=>decide (a∈A i),?_⟩
  funext i
  have he:=mem_testSet A (T i) a
  rw [ht i] at he
  change testBool (fun j=>decide (a∈A j)) (T i)=x i
  rw [←ha i]
  cases hv:testBool (fun j=>decide (a∈A j)) (T i)
  · have hnot :a∉H i:=by intro hm; have :=he.mp hm; simp [hv] at this
    simp [hnot]
  · have hyes:a∈H i:=he.mpr hv
    simp [hyes]

def permTuple (H:Fin k→Finset E) (e:Equiv.Perm (Fin k)) : Tuple E k :=
  fun j=>H (e.symm j)

theorem perm_size_eq (H:Fin k→Finset E) (H':Fin k→Finset E')
    (r p:ℕ) (hc:∀i,(H i).card=r) (hc':∀i,(H' i).card=r)
    (hp:∀i j,i≠j→(H i∩H j).card=p) (hp':∀i j,i≠j→(H' i∩H' j).card=p)
    (e:Equiv.Perm (Fin k)) :
    sizeProfile (permTuple H e)=sizeProfile (permTuple H' e) := by
  funext t
  rcases t with i|⟨ij,b⟩
  · simp [sizeProfile,testSet,permTuple,hc,hc']
  · have hne:e.symm ij.val.1≠e.symm ij.val.2:=fun h=> (ne_of_lt ij.property) (e.symm.injective h)
    cases b
    · simp [sizeProfile,testSet,permTuple,hp _ _ hne,hp' _ _ hne]
    · change (H (e.symm ij.val.1)∪H (e.symm ij.val.2)).card=
        (H' (e.symm ij.val.1)∪H' (e.symm ij.val.2)).card
      have h₁:=card_union_add_card_inter (s:=H (e.symm ij.val.1)) (t:=H (e.symm ij.val.2))
      have h₂:=card_union_add_card_inter (s:=H' (e.symm ij.val.1)) (t:=H' (e.symm ij.val.2))
      rw [hc,hc,hp _ _ hne] at h₁
      rw [hc',hc',hp' _ _ hne] at h₂
      omega

theorem perm_mark_eq (H:Fin k→Finset E) (H':Fin k→Finset E')
    (r p:ℕ) (hpr:p<r)
    (hc:∀i,(H i).card=r) (hc':∀i,(H' i).card=r)
    (hp:∀i j,i≠j→(H i∩H j).card=p) (hp':∀i j,i≠j→(H' i∩H' j).card=p)
    (hi:Function.Injective H)(hi':Function.Injective H')
    (e:Equiv.Perm (Fin k)) (t:Test k) (i:Fin k) :
    testSet (permTuple H e) t=H i ↔ testSet (permTuple H' e) t=H' i := by
  rcases t with j|⟨ij,b⟩
  · change H (e.symm j)=H i ↔ H' (e.symm j)=H' i
    exact ⟨fun h=>congrArg H' (hi h),fun h=>congrArg H (hi' h)⟩
  · have hne:e.symm ij.val.1≠e.symm ij.val.2:=fun h=> (ne_of_lt ij.property) (e.symm.injective h)
    cases b
    · change H (e.symm ij.val.1)∩H (e.symm ij.val.2)=H i ↔ H' (e.symm ij.val.1)∩H' (e.symm ij.val.2)=H' i
      have h₁: H (e.symm ij.val.1)∩H (e.symm ij.val.2)≠H i:=by
        intro h; have :=congrArg card h; rw [hp _ _ hne,hc] at this; omega
      have h₂: H' (e.symm ij.val.1)∩H' (e.symm ij.val.2)≠H' i:=by
        intro h; have :=congrArg card h; rw [hp' _ _ hne,hc'] at this; omega
      simp [h₁,h₂]
    · change H (e.symm ij.val.1)∪H (e.symm ij.val.2)=H i ↔ H' (e.symm ij.val.1)∪H' (e.symm ij.val.2)=H' i
      have h₁: H (e.symm ij.val.1)∪H (e.symm ij.val.2)≠H i:=by
        intro h
        have hh:=card_union_add_card_inter (s:=H (e.symm ij.val.1)) (t:=H (e.symm ij.val.2))
        rw [h,hc,hp _ _ hne,hc,hc] at hh; omega
      have h₂: H' (e.symm ij.val.1)∪H' (e.symm ij.val.2)≠H' i:=by
        intro h
        have hh:=card_union_add_card_inter (s:=H' (e.symm ij.val.1)) (t:=H' (e.symm ij.val.2))
        rw [h,hc',hp' _ _ hne,hc',hc'] at hh; omega
      simp [h₁,h₂]

theorem assigned_full_eq (H:Fin k→Finset E) (H':Fin k→Finset E')
    (r p:ℕ) (hpr:p<r)
    (hc:∀i,(H i).card=r) (hc':∀i,(H' i).card=r)
    (hp:∀i j,i≠j→(H i∩H j).card=p) (hp':∀i j,i≠j→(H' i∩H' j).card=p)
    (hi:Function.Injective H)(hi':Function.Injective H')
    (hpat:allPatterns H)(hpat':allPatterns H')
    (s:Test k→ℕ)(J:Finset (Test k))(f:J→Fin k)(hf:Function.Surjective f) :
    assignedCount H s J f=assignedCount H' s J f := by
  let chooseT:Fin k→J:=fun i=>Classical.choose (hf i)
  have hT(i:Fin k):f (chooseT i)=i:=Classical.choose_spec (hf i)
  let T:Fin k→Test k:=fun i=>(chooseT i).val
  have hsurj(A:Tuple E k)(ha:A∈assignedFinset H s J f):Function.Surjective (boolOutputs T):=
    assigned_outputs_surj H hpat A T (fun i=>by
      have he:=(mem_assigned H s J f A).mp ha
      change testSet A ((chooseT i).val)=H i
      rw [he.2,hT i])
  have hsurj'(A:Tuple E' k)(ha:A∈assignedFinset H' s J f):Function.Surjective (boolOutputs T):=
    assigned_outputs_surj H' hpat' A T (fun i=>by
      have he:=(mem_assigned H' s J f A).mp ha
      change testSet A ((chooseT i).val)=H' i
      rw [he.2,hT i])
  by_cases hs:Function.Surjective (boolOutputs T)
  · obtain ⟨e,he⟩:=surj_tests_identity T hs
    have hu(A:Tuple E k)(ha:A∈assignedFinset H s J f):A=permTuple H e:=by
      have hA:∀i,testSet A (T i)=H i:=by
        intro i
        change testSet A (chooseT i).val=H i
        rw [(mem_assigned H s J f A).mp ha |>.2,hT]
      funext i
      have hh:=hA (e.symm i)
      rw [he,show e (e.symm i)=i from e.apply_symm_apply i] at hh
      exact hh
    have hu'(A:Tuple E' k)(ha:A∈assignedFinset H' s J f):A=permTuple H' e:=by
      have hA:∀i,testSet A (T i)=H' i:=by
        intro i
        change testSet A (chooseT i).val=H' i
        rw [(mem_assigned H' s J f A).mp ha |>.2,hT]
      funext i
      have hh:=hA (e.symm i)
      rw [he,show e (e.symm i)=i from e.apply_symm_apply i] at hh
      exact hh
    have hm : permTuple H e∈assignedFinset H s J f ↔ permTuple H' e∈assignedFinset H' s J f :=by
      rw [mem_assigned,mem_assigned,perm_size_eq H H' r p hc hc' hp hp' e]
      constructor
      · rintro ⟨hs,h⟩
        exact ⟨hs,fun t=>(perm_mark_eq H H' r p hpr hc hc' hp hp' hi hi' e t.val (f t)).mp (h t)⟩
      · rintro ⟨hs,h⟩
        exact ⟨hs,fun t=>(perm_mark_eq H H' r p hpr hc hc' hp hp' hi hi' e t.val (f t)).mpr (h t)⟩
    unfold assignedCount
    by_cases hm₁:permTuple H e∈assignedFinset H s J f
    · have h₁:assignedFinset H s J f={permTuple H e}:=by
        ext A; simp only [mem_singleton]; exact ⟨hu A,fun h=>h.symm ▸ hm₁⟩
      have h₂:assignedFinset H' s J f={permTuple H' e}:=by
        ext A; simp only [mem_singleton]; exact ⟨hu' A,fun h=>h.symm ▸ hm.mp hm₁⟩
      simp [h₁,h₂]
    · have h₁:assignedFinset H s J f=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro A ha; exact hm₁ ((hu A ha) ▸ ha)
      have h₂:assignedFinset H' s J f=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro A ha; exact hm₁ (hm.mpr ((hu' A ha) ▸ ha))
      simp [h₁,h₂]
  · have h₁:assignedFinset H s J f=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      exact hs (hsurj A ha)
    have h₂:assignedFinset H' s J f=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      exact hs (hsurj' A ha)
    simp [assignedCount,h₁,h₂]

end
end GenusTutteStep
