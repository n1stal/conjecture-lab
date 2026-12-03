import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate193:LateChoice:=⟨34,[]⟩
theorem candidateCheck193:candidate193.coarseCheck 193=true:=by decide +kernel
#print axioms candidateCheck193
end FranklRecovery.Features
