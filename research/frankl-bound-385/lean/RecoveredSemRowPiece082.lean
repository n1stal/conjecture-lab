import RecoveredRowSemantics
import RecoveredSemRowBlock0277
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def pieceTree082:RowTree:=.branch (![⟨10000000,10000000⟩, ⟨4099997,4150003⟩, ⟨6768583,6786270⟩, ⟨8462895,8514132⟩, ⟨162292,166947⟩, ⟨-1146547,-1127800⟩, ⟨-266769,-256407⟩, ⟨9153770,9196614⟩, ⟨1773983,1805539⟩, ⟨2408747,2438128⟩, ⟨701247,742503⟩, ⟨3099997,3150003⟩, ⟨2099997,2150003⟩, ⟨1099997,1150003⟩, ⟨99997,150003⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨145202,162889⟩, ⟨1680997,1722253⟩]) (.leaf (rowBlock0277 2)) (.leaf (rowBlock0277 3))
theorem pieceChecked082:pieceTree082.semChecked:=⟨(rowBlockSound0277 2),(rowBlockSound0277 3)⟩
theorem pieceSpan082:pieceTree082.spanCheck 82=true:=by decide +kernel
theorem pieceValid082:pieceTree082.toHull.valid=true:=by decide +kernel
#print axioms pieceChecked082
#print axioms pieceSpan082
#print axioms pieceValid082
end FranklRecovery.Features
