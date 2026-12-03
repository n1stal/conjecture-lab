import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate174:LateChoice:=⟨31,[29,30]⟩
theorem candidateCheck174:candidate174.coarseCheck 174=true:=by decide +kernel
#print axioms candidateCheck174
end FranklRecovery.Features
