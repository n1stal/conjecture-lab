module
public import ESWeakSixSmallBranch3
@[expose] public section
namespace ErdosSos1986
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem six_native_color {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (he:G.card≤9) : GraphColorable 3 G := by
  classical
  by_cases h12:smEdge12∈G
  · by_cases h2:smEdge2∈G
    · exact smPiece0 hk he h12 h2
    · exact smPiece1 hk he h12 h2
  · by_cases h0:smEdge0∈G
    · exact smPiece2 hk he h12 h0
    · exact smPiece3 hk he h12 h0

end ErdosSos1986
