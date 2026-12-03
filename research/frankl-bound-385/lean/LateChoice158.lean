import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate158:LateChoice:=⟨26,[27]⟩
theorem candidateCheck158:candidate158.coarseCheck 158=true:=by decide +kernel
#print axioms candidateCheck158
end FranklRecovery.Features
