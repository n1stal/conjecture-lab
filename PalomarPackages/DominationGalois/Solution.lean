module

public import OboudiGalois

@[expose] public section

namespace Oboudi
open Polynomial Finset
variable {V : Type*} [hF : Fintype V] [hE : DecidableEq V] (G : SimpleGraph V) [hA : DecidableRel G.Adj]
theorem gal_question_four (hodd : Odd (Nat.card ((D G).map (Int.castRingHom ℚ)).Gal)) :
    Nat.card ((D G).map (Int.castRingHom ℚ)).Gal = 1 := by
  exact domination_odd_gal_trivial G hodd
#print axioms gal_question_four
end Oboudi
