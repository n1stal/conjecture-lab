import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate154:LateChoice:=⟨26,[25,27]⟩
theorem candidateCheck154:candidate154.coarseCheck 154=true:=by decide +kernel
#print axioms candidateCheck154
end FranklRecovery.Features
