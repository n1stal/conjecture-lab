import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate055:LateChoice:=⟨7,[3,4,5,6]⟩
theorem candidateCheck055:candidate055.coarseCheck 55=true:=by decide +kernel
#print axioms candidateCheck055
end FranklRecovery.Features
