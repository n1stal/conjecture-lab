import RecoveredRowSemantics
import RecoveredSemRowBlock0277
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def pieceTree084:RowTree:=.branch (![⟨10000000,10000000⟩, ⟨4199997,4250003⟩, ⟨6802918,6818549⟩, ⟨8564508,8614047⟩, ⟨153507,158166⟩, ⟨-1109688,-1091098⟩, ⟨-253286,-242924⟩, ⟨9239448,9282292⟩, ⟨1752996,1784769⟩, ⟨2425497,2454378⟩, ⟨633747,676003⟩, ⟨3199997,3250003⟩, ⟨2199997,2250003⟩, ⟨1199997,1250003⟩, ⟨199997,250003⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨112923,128554⟩, ⟨1763997,1806253⟩]) (.leaf (rowBlock0277 6)) (.leaf (rowBlock0277 7))
theorem pieceChecked084:pieceTree084.semChecked:=⟨(rowBlockSound0277 6),(rowBlockSound0277 7)⟩
theorem pieceSpan084:pieceTree084.spanCheck 84=true:=by decide +kernel
theorem pieceValid084:pieceTree084.toHull.valid=true:=by decide +kernel
#print axioms pieceChecked084
#print axioms pieceSpan084
#print axioms pieceValid084
end FranklRecovery.Features
