module
public import GenusModel
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E E':Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

def restrictTuple (a d:ℕ) (A:Tuple E (a+d)) : Tuple E a :=
  fun i=>A (Fin.castAdd d i)

def extendTest (a d:ℕ) : Test a→Test (a+d)
  | .inl i => .inl (Fin.castAdd d i)
  | .inr ⟨p,b⟩ => .inr ⟨⟨(Fin.castAdd d p.val.1,Fin.castAdd d p.val.2),p.property⟩,b⟩

def restrictProfile (a d:ℕ) (p:Test (a+d)→ℕ×ℕ) : Test a→ℕ×ℕ :=
  p ∘ extendTest a d

theorem testSet_restrict (a d:ℕ) (A:Tuple E (a+d)) (t:Test a) :
    testSet (restrictTuple a d A) t=testSet A (extendTest a d t) := by
  rcases t with i|⟨p,b⟩
  · rfl
  · cases b <;> rfl

theorem genusProfile_restrict (M:Matroid E) (a d:ℕ) (A:Tuple E (a+d)) :
    genusProfile M (restrictTuple a d A)=restrictProfile a d (genusProfile M A) := by
  funext t
  simp only [genusProfile,restrictProfile,Function.comp_apply,testSet_restrict]

def tupleSplit (a d:ℕ) : Tuple E (a+d) ≃ Tuple E a × Tuple E d where
  toFun A := (restrictTuple a d A,fun j=>A (Fin.natAdd a j))
  invFun p := Fin.addCases p.1 p.2
  left_inv A := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [restrictTuple]
    · intro j
      simp
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [restrictTuple]
    · funext j
      simp

def restrictEventEquiv (M:Matroid E) (a d:ℕ) (P:(Test a→ℕ×ℕ)→Prop) :
    {A:Tuple E (a+d) // P (restrictProfile a d (genusProfile M A))} ≃
      {A:Tuple E a // P (genusProfile M A)} × Tuple E d where
  toFun A := (⟨(tupleSplit a d A.val).1,by
    change P (genusProfile M (restrictTuple a d A.val))
    rw [genusProfile_restrict]
    exact A.property⟩,(tupleSplit a d A.val).2)
  invFun p := ⟨(tupleSplit a d).symm (p.1.val,p.2),by
    rw [←genusProfile_restrict]
    have h : restrictTuple a d ((tupleSplit a d).symm (p.1.val,p.2))=p.1.val :=
      congrArg Prod.fst ((tupleSplit a d).apply_symm_apply (p.1.val,p.2))
    rw [h]
    exact p.1.property⟩
  left_inv A := by
    apply Subtype.ext
    exact (tupleSplit a d).symm_apply_apply A.val
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst ((tupleSplit a d).apply_symm_apply (p.1.val,p.2))
    · change ((tupleSplit a d) ((tupleSplit a d).symm (p.1.val,p.2))).2=p.2
      exact congrArg Prod.snd ((tupleSplit a d).apply_symm_apply (p.1.val,p.2))

theorem restrict_event_count (M:Matroid E) (a d:ℕ) (P:(Test a→ℕ×ℕ)→Prop) :
    Nat.card {A:Tuple E (a+d) // P (restrictProfile a d (genusProfile M A))} =
      Nat.card {A:Tuple E a // P (genusProfile M A)} * Fintype.card (Tuple E d) := by
  rw [Nat.card_congr (restrictEventEquiv M a d P),Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]


end
end GenusTutteStep
