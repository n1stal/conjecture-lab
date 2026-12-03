import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate156:LateChoice:=⟨26,[25,27]⟩
theorem candidateCheck156:candidate156.coarseCheck 156=true:=by decide +kernel
#print axioms candidateCheck156
end FranklRecovery.Features
