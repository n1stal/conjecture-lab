import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate036:LateChoice:=⟨1,[2,3,9]⟩
theorem candidateCheck036:candidate036.coarseCheck 36=true:=by decide +kernel
#print axioms candidateCheck036
end FranklRecovery.Features
