import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate157:LateChoice:=⟨26,[25,27]⟩
theorem candidateCheck157:candidate157.coarseCheck 157=true:=by decide +kernel
#print axioms candidateCheck157
end FranklRecovery.Features
