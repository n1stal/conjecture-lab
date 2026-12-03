import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate077:LateChoice:=⟨8,[5,6,7]⟩
theorem candidateCheck077:candidate077.coarseCheck 77=true:=by decide +kernel
#print axioms candidateCheck077
end FranklRecovery.Features
