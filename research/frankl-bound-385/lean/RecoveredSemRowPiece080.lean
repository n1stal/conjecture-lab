import RecoveredRowSemantics
import RecoveredSemRowBlock0276
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def pieceTree080:RowTree:=.branch (![⟨10000000,10000000⟩, ⟨3999997,4050003⟩, ⟨6730114,6749872⟩, ⟨8357864,8410813⟩, ⟨171055,175692⟩, ⟨-1184031,-1165127⟩, ⟨-279356,-268994⟩, ⟨9068092,9110936⟩, ⟨1791647,1822984⟩, ⟨2389997,2419878⟩, ⟨764747,805003⟩, ⟨2999997,3050003⟩, ⟨1999997,2050003⟩, ⟨999997,1050003⟩, ⟨-2,50003⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨-2,2⟩, ⟨181600,201358⟩, ⟨1599997,1640253⟩]) (.leaf (rowBlock0276 6)) (.leaf (rowBlock0276 7))
theorem pieceChecked080:pieceTree080.semChecked:=⟨(rowBlockSound0276 6),(rowBlockSound0276 7)⟩
theorem pieceSpan080:pieceTree080.spanCheck 80=true:=by decide +kernel
theorem pieceValid080:pieceTree080.toHull.valid=true:=by decide +kernel
#print axioms pieceChecked080
#print axioms pieceSpan080
#print axioms pieceValid080
end FranklRecovery.Features
