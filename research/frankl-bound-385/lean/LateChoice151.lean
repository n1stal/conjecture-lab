import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate151:LateChoice:=⟨26,[25,27]⟩
theorem candidateCheck151:candidate151.coarseCheck 151=true:=by decide +kernel
#print axioms candidateCheck151
end FranklRecovery.Features
