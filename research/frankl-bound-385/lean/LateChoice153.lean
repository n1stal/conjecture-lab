import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate153:LateChoice:=⟨26,[25,27]⟩
theorem candidateCheck153:candidate153.coarseCheck 153=true:=by decide +kernel
#print axioms candidateCheck153
end FranklRecovery.Features
