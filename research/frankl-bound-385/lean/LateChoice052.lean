import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate052:LateChoice:=⟨7,[3,4,5,6,9]⟩
theorem candidateCheck052:candidate052.coarseCheck 52=true:=by decide +kernel
#print axioms candidateCheck052
end FranklRecovery.Features
