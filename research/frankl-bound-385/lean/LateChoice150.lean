import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate150:LateChoice:=⟨26,[25,27]⟩
theorem candidateCheck150:candidate150.coarseCheck 150=true:=by decide +kernel
#print axioms candidateCheck150
end FranklRecovery.Features
