module
public import NPBlockData
public import Mathlib.Data.Fintype.Powerset
@[expose] public section
namespace PureMulti

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem np_small_cover : ∀ S : Finset (Fin 9), S.card ≤ 2 →
    ∃ i j k : Fin 9, i<j ∧ j<k ∧ ¬ npBad {i,j,k} ∧ S ⊆ {i,j,k} := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem np_large_cover : ∀ S : Finset (Fin 9), 3 ≤ S.card → ¬npBad S →
    ∃ i j k : Fin 9, i<j ∧ j<k ∧ ¬ npBad {i,j,k} ∧ {i,j,k} ⊆ S := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem np_bad_cover : ∀ S : Finset (Fin 9), npBad S →
    S.card=3 ∧ ∃ i j k : Fin 9, i<j ∧ j<k ∧ S={i,j,k} := by
  decide +kernel

#print axioms np_small_cover
#print axioms np_large_cover
#print axioms np_bad_cover
end PureMulti
