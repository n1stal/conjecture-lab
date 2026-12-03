import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate124:LateChoice:=⟨17,[]⟩
theorem candidateCheck124:candidate124.coarseCheck 124=true:=by decide +kernel
#print axioms candidateCheck124
end FranklRecovery.Features
