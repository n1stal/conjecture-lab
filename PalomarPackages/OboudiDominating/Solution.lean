module

public import OboudiGlobal

@[expose] public section

namespace Oboudi
open Finset Polynomial
variable {V : Type*} [hF : Fintype V] [hE : DecidableEq V] (G : SimpleGraph V) [hA : DecidableRel G.Adj]
theorem oboudi_conjecture (hs:((D G).map (Int.castRingHom ℝ)).Splits) : Sunlike G := by
  exact conjecture G hs
#print axioms oboudi_conjecture
end Oboudi
