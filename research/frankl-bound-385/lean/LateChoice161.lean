import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate161:LateChoice:=⟨26,[27]⟩
theorem candidateCheck161:candidate161.coarseCheck 161=true:=by decide +kernel
#print axioms candidateCheck161
end FranklRecovery.Features
