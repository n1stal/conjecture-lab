import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate184:LateChoice:=⟨31,[29,30]⟩
theorem candidateCheck184:candidate184.coarseCheck 184=true:=by decide +kernel
#print axioms candidateCheck184
end FranklRecovery.Features
