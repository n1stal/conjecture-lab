import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate073:LateChoice:=⟨7,[5,6,8]⟩
theorem candidateCheck073:candidate073.coarseCheck 73=true:=by decide +kernel
#print axioms candidateCheck073
end FranklRecovery.Features
