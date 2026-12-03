import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate095:LateChoice:=⟨8,[]⟩
theorem candidateCheck095:candidate095.coarseCheck 95=true:=by decide +kernel
#print axioms candidateCheck095
end FranklRecovery.Features
