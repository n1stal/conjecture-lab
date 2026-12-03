import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate177:LateChoice:=⟨31,[29,30]⟩
theorem candidateCheck177:candidate177.coarseCheck 177=true:=by decide +kernel
#print axioms candidateCheck177
end FranklRecovery.Features
