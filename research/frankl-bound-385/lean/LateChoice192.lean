import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate192:LateChoice:=⟨34,[]⟩
theorem candidateCheck192:candidate192.coarseCheck 192=true:=by decide +kernel
#print axioms candidateCheck192
end FranklRecovery.Features
