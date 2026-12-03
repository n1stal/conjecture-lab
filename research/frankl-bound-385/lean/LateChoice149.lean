import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate149:LateChoice:=⟨26,[25]⟩
theorem candidateCheck149:candidate149.coarseCheck 149=true:=by decide +kernel
#print axioms candidateCheck149
end FranklRecovery.Features
