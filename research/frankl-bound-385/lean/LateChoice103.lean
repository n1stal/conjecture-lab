import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate103:LateChoice:=⟨8,[10,11]⟩
theorem candidateCheck103:candidate103.coarseCheck 103=true:=by decide +kernel
#print axioms candidateCheck103
end FranklRecovery.Features
