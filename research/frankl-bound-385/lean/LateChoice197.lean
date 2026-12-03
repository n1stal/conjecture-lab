import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate197:LateChoice:=⟨34,[35,37]⟩
theorem candidateCheck197:candidate197.coarseCheck 197=true:=by decide +kernel
#print axioms candidateCheck197
end FranklRecovery.Features
