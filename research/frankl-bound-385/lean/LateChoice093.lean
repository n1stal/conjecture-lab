import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate093:LateChoice:=⟨8,[]⟩
theorem candidateCheck093:candidate093.coarseCheck 93=true:=by decide +kernel
#print axioms candidateCheck093
end FranklRecovery.Features
