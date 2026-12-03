import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate136:LateChoice:=⟨21,[20,22,23,24]⟩
theorem candidateCheck136:candidate136.coarseCheck 136=true:=by decide +kernel
#print axioms candidateCheck136
end FranklRecovery.Features
