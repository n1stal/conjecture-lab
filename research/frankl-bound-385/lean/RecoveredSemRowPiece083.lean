import RecoveredRowSemantics
import RecoveredSemRowBlock0277
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def pieceTree083:RowTree:=.branch (![⟨10000000,10000000⟩, ⟨4149997,4200003⟩, ⟨6786265,6802923⟩, ⟨8514127,8564513⟩, ⟨157901,162559⟩, ⟨-1128039,-1109371⟩, ⟨-260139,-249777⟩, ⟨9196609,9239453⟩, ⟨1763918,1795583⟩, ⟨2417372,2446503⟩, ⟨667997,709753⟩, ⟨3149997,3200003⟩, ⟨2149997,2200003⟩, ⟨1149997,1200003⟩, ⟨149997,200003⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨128549,145207⟩, ⟨1722247,1764003⟩]) (.leaf (rowBlock0277 4)) (.leaf (rowBlock0277 5))
theorem pieceChecked083:pieceTree083.semChecked:=⟨(rowBlockSound0277 4),(rowBlockSound0277 5)⟩
theorem pieceSpan083:pieceTree083.spanCheck 83=true:=by decide +kernel
theorem pieceValid083:pieceTree083.toHull.valid=true:=by decide +kernel
#print axioms pieceChecked083
#print axioms pieceSpan083
#print axioms pieceValid083
end FranklRecovery.Features
