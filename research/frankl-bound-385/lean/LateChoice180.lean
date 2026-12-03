import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate180:LateChoice:=⟨31,[29,30]⟩
theorem candidateCheck180:candidate180.coarseCheck 180=true:=by decide +kernel
#print axioms candidateCheck180
end FranklRecovery.Features
