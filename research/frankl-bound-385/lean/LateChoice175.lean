import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate175:LateChoice:=⟨31,[29,30]⟩
theorem candidateCheck175:candidate175.coarseCheck 175=true:=by decide +kernel
#print axioms candidateCheck175
end FranklRecovery.Features
