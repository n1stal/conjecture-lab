module
public import CausalProof.SolvablePrograms
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace CommonMonodromy
open SameOrderBox
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

local instance (p:Prop):Decidable p:=Classical.propDecidable p

namespace SyncProgram
variable {q:ℕ}[NeZero q]{A B X Y:Type}

theorem evaluate_congr (P:SyncProgram q A B X Y)(x:X)(y:Y)
    (u v:ℕ → ZMod q)(j:ℕ)(h:∀ k,j ≤ k → u k=v k):
    P.evaluate x y u j=P.evaluate x y v j := by
  induction P generalizing j with
  | stop => rfl
  | next f g R ih => 
    have he:=h j le_rfl
    simp only [evaluate,he]
    apply ih
    exact fun k hk => h k (by omega)

/-- Exact physical finite law, summing over the next independent
uniform resource digit and its literal translated Bob digit. -/
def law : {X Y:Type} → SyncProgram q A B X Y → X → Y → A → B → ℚ
  | _,_,.stop f g,x,y,a,b => if f x=a∧g y=b then 1 else 0
  | _,_,.next f g P,x,y,a,b => 
    (∑ z:ZMod q,law P (x,z) (y,z+bitProduct (f x) (g y) q) a b)/(q:ℚ)

/-- Marginal laws are physical local recursive query laws. -/
def leftLaw : {X Y:Type} → SyncProgram q A B X Y → X → A → ℚ
  | _,_,.stop f _,x,a => if f x=a then 1 else 0
  | _,_,.next _ _ P,x,a => 
    (∑ z:ZMod q,leftLaw P (x,z) a)/(q:ℚ)

def rightLaw : {X Y:Type} → SyncProgram q A B X Y → Y → B → ℚ
  | _,_,.stop _ g,y,b => if g y=b then 1 else 0
  | _,_,.next _ _ P,y,b => 
    (∑ z:ZMod q,rightLaw P (y,z) b)/(q:ℚ)

theorem law_nonneg (P:SyncProgram q A B X Y)(x:X)(y:Y)(a:A)(b:B):
    0 ≤ law P x y a b := by
  induction P with
  | stop f g => unfold law;split <;> norm_num
  | next f g P ih => 
    unfold law
    apply div_nonneg (Finset.sum_nonneg (fun z _ => ih _ _)) (by positivity)

theorem left_mass [Fintype B](P:SyncProgram q A B X Y)(x:X)(y:Y)(a:A):
    (∑ b:B,law P x y a b)=leftLaw P x a := by
  classical
  induction P with
  | stop f g => 
    by_cases h:f x=a
    · simp [law,leftLaw,h,eq_comm]
    · simp [law,leftLaw,h]
  | next f g P ih => 
    simp only [law,leftLaw,←Finset.sum_div]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    exact ih _ _

theorem right_mass [Fintype A](P:SyncProgram q A B X Y)(x:X)(y:Y)(b:B):
    (∑ a:A,law P x y a b)=rightLaw P y b := by
  classical
  induction P with
  | stop f g => 
    by_cases h:g y=b
    · simp [law,rightLaw,h,eq_comm]
    · simp [law,rightLaw,h]
  | next f g P ih => 
    simp only [law,rightLaw,←Finset.sum_div]
    rw [Finset.sum_comm]
    congr 1
    calc
      _=∑ z:ZMod q,rightLaw P (y,z+bitProduct (f x) (g y) q) b:=
        Finset.sum_congr rfl (fun z _ => ih _ _)
      _=_:=Fintype.sum_equiv (Equiv.addRight (bitProduct (f x) (g y) q)) _ _ (fun _ => rfl)

theorem left_norm [Fintype A](P:SyncProgram q A B X Y)(x:X):
    (∑ a:A,leftLaw P x a)=1 := by
  classical
  induction P with
  | stop f g => simp [leftLaw,eq_comm]
  | next f g P ih => 
    simp only [leftLaw,←Finset.sum_div]
    rw [Finset.sum_comm]
    simp only [ih,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (NeZero.ne q))

theorem right_norm [Fintype B](P:SyncProgram q A B X Y)(y:Y):
    (∑ b:B,rightLaw P y b)=1 := by
  classical
  induction P with
  | stop f g => simp [rightLaw,eq_comm]
  | next f g P ih => 
    simp only [rightLaw,←Finset.sum_div]
    rw [Finset.sum_comm]
    simp only [ih,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (NeZero.ne q))

/-- Every positive cell of the actual counted finite law comes from
a real resource tape of the literal program, and not from a
postselected or unphysical branch. -/
theorem positive_has_evaluation (P:SyncProgram q A B X Y)(x:X)(y:Y)
    (a:A)(b:B)(h:0 < law P x y a b)(j:ℕ):
    ∃ tape:ℕ → ZMod q,P.evaluate x y tape j=(a,b) := by
  classical
  induction P generalizing j with
  | stop f g => 
    unfold law at h
    by_cases he:f x=a∧g y=b
    · exact ⟨fun _ => 0,Prod.ext he.1 he.2⟩
    · simp [he] at h
  | next f g P ih => 
    unfold law at h
    have hsum:0 < (∑ z:ZMod q,law P (x,z)
        (y,z+bitProduct (f x) (g y) q) a b):=
      (div_pos_iff_of_pos_right (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q) : 0 < (q:ℚ))).mp h
    obtain ⟨z,hz⟩:∃ z:ZMod q,0 < law P (x,z)
        (y,z+bitProduct (f x) (g y) q) a b:=by
      by_contra hn
      push Not at hn
      exact (not_lt_of_ge (Finset.sum_nonpos (fun z _ => hn z))) hsum
    obtain ⟨t,ht⟩:=ih (x,z) (y,z+bitProduct (f x) (g y) q) hz (j+1)
    let tape:=Function.update t j z
    have hj:tape j=z:=Function.update_self _ _ _
    refine ⟨tape,?_⟩
    simp only [evaluate,hj]
    rw [P.evaluate_congr _ _ tape t (j+1) (fun k hk => Function.update_of_ne (by omega) _ _)]
    exact ht

theorem zero_if_unattained (P:SyncProgram q A B X Y)(x:X)(y:Y)(a:A)(b:B)
    (h:∀ tape j,P.evaluate x y tape j≠(a,b)):
    law P x y a b=0 := by
  apply le_antisymm _ (law_nonneg P x y a b)
  by_contra hn
  have hp:0 < law P x y a b:=lt_of_not_ge hn
  obtain ⟨t,ht⟩:=positive_has_evaluation P x y a b hp 0
  exact h t 0 ht

end SyncProgram

/-- The literal finite program law is nonsignalling by its two
recursive marginal laws. These are actual rational probabilities. -/
theorem finite_program_NS {q:ℕ}[NeZero q]{X Y A B:Type}[Fintype A][Fintype B]
    (P:SyncProgram q A B X Y):
    (∀ x y a b,0 ≤ P.law x y a b) ∧
    (∀ x y a,(∑ b:B,P.law x y a b)=P.leftLaw x a) ∧
    (∀ x y b,(∑ a:A,P.law x y a b)=P.rightLaw y b) ∧
    (∀ x,(∑ a:A,P.leftLaw x a)=1) ∧
    (∀ y,(∑ b:B,P.rightLaw y b)=1) :=
  ⟨P.law_nonneg,P.left_mass,P.right_mass,P.left_norm,P.right_norm⟩

#print axioms SyncProgram.positive_has_evaluation
#print axioms finite_program_NS
end CommonMonodromy
