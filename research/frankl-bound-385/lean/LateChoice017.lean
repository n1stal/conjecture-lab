import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate017:LateChoice:=⟨9,[0,1]⟩
theorem candidateCheck017:candidate017.coarseCheck 17=true:=by decide +kernel
#print axioms candidateCheck017
end FranklRecovery.Features
