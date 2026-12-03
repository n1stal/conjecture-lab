import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate147:LateChoice:=⟨26,[25]⟩
theorem candidateCheck147:candidate147.coarseCheck 147=true:=by decide +kernel
#print axioms candidateCheck147
end FranklRecovery.Features
