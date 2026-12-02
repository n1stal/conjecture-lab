module
public import WagnerWitnessGraph
@[expose] public section
namespace Wagner

def mobiusPerm : Fin 8 ≃ Fin 8 where
  toFun := ![0,2,5,1,4,3,7,6]
  invFun := ![0,3,1,5,4,2,7,6]
  left_inv := by decide
  right_inv := by decide

def witnessAdj (u v:Fin 8) : Prop :=
  ∃ i:Fin 12, witnessEnds i=(u,v) ∨ witnessEnds i=(v,u)

instance witnessAdjDec : DecidableRel witnessAdj := fun _ _ =>
  inferInstanceAs (Decidable (∃ _i:Fin 12, _ ∨ _))

def mobiusAdj (u v:Fin 8) : Prop :=
  (u.val+1)%8=v.val ∨ (v.val+1)%8=u.val ∨ (u.val+4)%8=v.val

instance mobiusAdjDec : DecidableRel mobiusAdj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

theorem witness_is_mobius : ∀ u v, witnessAdj u v ↔ mobiusAdj (mobiusPerm u) (mobiusPerm v) := by decide

theorem witness_mobius_marked :
  (mobiusPerm (witnessEnds 10).1,mobiusPerm (witnessEnds 10).2)=(7,6) ∧
  (mobiusPerm (witnessEnds 11).1,mobiusPerm (witnessEnds 11).2)=(0,4) := by decide

#print axioms witness_is_mobius
end Wagner
