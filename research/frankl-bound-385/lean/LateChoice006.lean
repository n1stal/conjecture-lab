import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate006:LateChoice:=⟨0,[]⟩
theorem candidateCheck006:candidate006.coarseCheck 6=true:=by decide +kernel
#print axioms candidateCheck006
end FranklRecovery.Features
