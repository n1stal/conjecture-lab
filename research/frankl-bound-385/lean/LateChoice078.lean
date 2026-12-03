import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate078:LateChoice:=⟨8,[6,7]⟩
theorem candidateCheck078:candidate078.coarseCheck 78=true:=by decide +kernel
#print axioms candidateCheck078
end FranklRecovery.Features
