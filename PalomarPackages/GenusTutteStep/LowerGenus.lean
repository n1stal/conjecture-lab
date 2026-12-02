module
public import TupleRestrict
public import GeneralProfile
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E E':Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
theorem lower_event_eq (M:Matroid E)(M':Matroid E') (hM:M.E=Set.univ)(hM':M'.E=Set.univ)
    (a d:ℕ) (hk:0<a+d) (he:genusTutte M (a+d)=genusTutte M' (a+d))
    (P:(Test a→ℕ×ℕ)→Prop) :
    Nat.card {A:Tuple E a // P (genusProfile M A)} =
      Nat.card {A:Tuple E' a // P (genusProfile M' A)} := by
  have h:=general_event_eq M M' hk he (fun p=>P (restrictProfile a d p))
  rw [restrict_event_count,restrict_event_count] at h
  have hc:=card_eq_of_genus M M' hM hM' hk he
  have ht:Fintype.card (Tuple E d)=Fintype.card (Tuple E' d):=by
    simp only [Tuple,Fintype.card_fun,Fintype.card_fin,Fintype.card_finset,hc]
  rw [←ht] at h
  exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.mpr ⟨fun _=>∅⟩) h

#print axioms lower_event_eq
end
end GenusTutteStep
