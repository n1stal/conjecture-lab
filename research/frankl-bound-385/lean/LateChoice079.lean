import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate079:LateChoice:=⟨8,[6,7]⟩
theorem candidateCheck079:candidate079.coarseCheck 79=true:=by decide +kernel
#print axioms candidateCheck079
end FranklRecovery.Features
