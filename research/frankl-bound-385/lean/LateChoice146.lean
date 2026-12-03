import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate146:LateChoice:=⟨26,[25]⟩
theorem candidateCheck146:candidate146.coarseCheck 146=true:=by decide +kernel
#print axioms candidateCheck146
end FranklRecovery.Features
