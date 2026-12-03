import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate152:LateChoice:=⟨26,[25,27]⟩
theorem candidateCheck152:candidate152.coarseCheck 152=true:=by decide +kernel
#print axioms candidateCheck152
end FranklRecovery.Features
