import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate061:LateChoice:=⟨7,[4,5,6]⟩
theorem candidateCheck061:candidate061.coarseCheck 61=true:=by decide +kernel
#print axioms candidateCheck061
end FranklRecovery.Features
