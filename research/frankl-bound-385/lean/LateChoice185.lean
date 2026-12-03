import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate185:LateChoice:=⟨31,[29,30]⟩
theorem candidateCheck185:candidate185.coarseCheck 185=true:=by decide +kernel
#print axioms candidateCheck185
end FranklRecovery.Features
