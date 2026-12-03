import RecoveredRowSemantics
import RecoveredSemRowBlock0277
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def pieceTree081:RowTree:=.branch (![⟨10000000,10000000⟩, ⟨4049997,4100003⟩, ⟨6749867,6768588⟩, ⟨8410808,8462900⟩, ⟨166678,171326⟩, ⟨-1165210,-1146385⟩, ⟨-273175,-262813⟩, ⟨9110931,9153775⟩, ⟨1783218,1814665⟩, ⟨2399622,2429253⟩, ⟨733497,774253⟩, ⟨3049997,3100003⟩, ⟨2049997,2100003⟩, ⟨1049997,1100003⟩, ⟨49997,100003⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨162884,181605⟩, ⟨1640247,1681003⟩]) (.leaf (rowBlock0277 0)) (.leaf (rowBlock0277 1))
theorem pieceChecked081:pieceTree081.semChecked:=⟨(rowBlockSound0277 0),(rowBlockSound0277 1)⟩
theorem pieceSpan081:pieceTree081.spanCheck 81=true:=by decide +kernel
theorem pieceValid081:pieceTree081.toHull.valid=true:=by decide +kernel
#print axioms pieceChecked081
#print axioms pieceSpan081
#print axioms pieceValid081
end FranklRecovery.Features
