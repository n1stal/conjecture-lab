module
public import MarkedCount
@[expose] public section
namespace GenusTutteStep
open Classical Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {E E':Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
variable {k h:ℕ}

def tupleEquiv (e:E≃E') (k:ℕ) : Tuple E k≃Tuple E' k :=
  Equiv.piCongrRight (fun _=>e.finsetCongr)

@[simp] theorem tupleEquiv_apply (e:E≃E') (A:Tuple E k) (i:Fin k) :
    tupleEquiv e k A i=(A i).map e.toEmbedding := rfl

theorem testSet_equiv (e:E≃E') (A:Tuple E k) (t:Test k) :
    testSet (tupleEquiv e k A) t=(testSet A t).map e.toEmbedding := by
  rcases t with i|⟨p,b⟩
  · rfl
  · cases b <;> simp [testSet,Finset.map_union,Finset.map_inter]

theorem sizeProfile_equiv (e:E≃E') (A:Tuple E k) :
    sizeProfile (tupleEquiv e k A)=sizeProfile A := by
  funext t
  simp [sizeProfile,testSet_equiv]

theorem assigned_relabel (H:Fin h→Finset E) (H':Fin h→Finset E') (s:Test k→ℕ)
    (J:Finset (Test k)) (f:J→Fin h) (e:E≃E')
    (he:∀ t:J,(H (f t)).map e.toEmbedding=H' (f t)) :
    assignedCount H s J f=assignedCount H' s J f := by
  unfold assignedCount
  apply Finset.card_equiv (tupleEquiv e k)
  intro A
  rw [mem_assigned,mem_assigned,sizeProfile_equiv]
  apply and_congr_right
  intro _
  constructor
  · intro h t
    rw [testSet_equiv,h t,he t]
  · intro h t
    apply e.finsetCongr.injective
    change (testSet A t.val).map e.toEmbedding=(H (f t)).map e.toEmbedding
    rw [he t,←testSet_equiv,h t]

end
end GenusTutteStep
