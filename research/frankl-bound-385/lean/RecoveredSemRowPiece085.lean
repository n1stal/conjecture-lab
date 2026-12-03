import RecoveredRowSemantics
import RecoveredSemRowBlock0278
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def pieceTree085:RowTree:=.branch (![⟨10000000,10000000⟩, ⟨4249997,4300003⟩, ⟨6818544,6833152⟩, ⟨8614042,8662736⟩, ⟨149115,153771⟩, ⟨-1091493,-1072981⟩, ⟨-246211,-235848⟩, ⟨9282286,9320147⟩, ⟨1741189,1773070⟩, ⟨2433122,2461753⟩, ⟨598497,641253⟩, ⟨3249997,3300003⟩, ⟨2249997,2300003⟩, ⟨1249997,1300003⟩, ⟨249997,300003⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨98320,112928⟩, ⟨1806247,1849003⟩]) (.leaf (rowBlock0278 0)) (.leaf (rowBlock0278 1))
theorem pieceChecked085:pieceTree085.semChecked:=⟨(rowBlockSound0278 0),(rowBlockSound0278 1)⟩
theorem pieceSpan085:pieceTree085.spanCheck 85=true:=by decide +kernel
theorem pieceValid085:pieceTree085.toHull.valid=true:=by decide +kernel
#print axioms pieceChecked085
#print axioms pieceSpan085
#print axioms pieceValid085
end FranklRecovery.Features
