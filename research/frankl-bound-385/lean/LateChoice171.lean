import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate171:LateChoice:=⟨31,[29,30]⟩
theorem candidateCheck171:candidate171.coarseCheck 171=true:=by decide +kernel
#print axioms candidateCheck171
end FranklRecovery.Features
