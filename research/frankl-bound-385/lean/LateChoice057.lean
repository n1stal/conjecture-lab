import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate057:LateChoice:=⟨7,[3,4,5,6]⟩
theorem candidateCheck057:candidate057.coarseCheck 57=true:=by decide +kernel
#print axioms candidateCheck057
end FranklRecovery.Features
