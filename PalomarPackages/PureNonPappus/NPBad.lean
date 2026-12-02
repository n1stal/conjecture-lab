module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.Basic
@[expose] public section
namespace PureMulti
def npBadSets : Finset (Finset (Fin 9)) :=
  {{0,1,2},{0,5,7},{0,4,6},{1,3,6},{1,5,8},{2,3,7},{2,4,8},{3,4,5}}
end PureMulti
namespace PureMulti
def npBad (s : Finset (Fin 9)) : Prop := s ∈ npBadSets
instance (s : Finset (Fin 9)) : Decidable (npBad s) := inferInstanceAs (Decidable (s ∈ npBadSets))
def npRank (s : Finset (Fin 9)) : ℕ := if npBad s then 2 else min s.card 3
end PureMulti
