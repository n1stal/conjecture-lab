import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate144:LateChoice:=⟨26,[24,25]⟩
theorem candidateCheck144:candidate144.coarseCheck 144=true:=by decide +kernel
#print axioms candidateCheck144
end FranklRecovery.Features
