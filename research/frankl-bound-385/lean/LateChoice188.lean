import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate188:LateChoice:=⟨34,[30,31,33]⟩
theorem candidateCheck188:candidate188.coarseCheck 188=true:=by decide +kernel
#print axioms candidateCheck188
end FranklRecovery.Features
