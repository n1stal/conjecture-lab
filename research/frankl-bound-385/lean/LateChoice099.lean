import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate099:LateChoice:=⟨8,[]⟩
theorem candidateCheck099:candidate099.coarseCheck 99=true:=by decide +kernel
#print axioms candidateCheck099
end FranklRecovery.Features
