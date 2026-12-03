import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate195:LateChoice:=⟨34,[35]⟩
theorem candidateCheck195:candidate195.coarseCheck 195=true:=by decide +kernel
#print axioms candidateCheck195
end FranklRecovery.Features
