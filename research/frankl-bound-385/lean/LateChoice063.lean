import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate063:LateChoice:=⟨7,[4,5,6]⟩
theorem candidateCheck063:candidate063.coarseCheck 63=true:=by decide +kernel
#print axioms candidateCheck063
end FranklRecovery.Features
