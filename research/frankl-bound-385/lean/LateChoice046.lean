import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate046:LateChoice:=⟨7,[2,3,4,5,6,9]⟩
theorem candidateCheck046:candidate046.coarseCheck 46=true:=by decide +kernel
#print axioms candidateCheck046
end FranklRecovery.Features
