import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate086:LateChoice:=⟨8,[]⟩
theorem candidateCheck086:candidate086.coarseCheck 86=true:=by decide +kernel
#print axioms candidateCheck086
end FranklRecovery.Features
