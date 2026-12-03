import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate189:LateChoice:=⟨34,[31]⟩
theorem candidateCheck189:candidate189.coarseCheck 189=true:=by decide +kernel
#print axioms candidateCheck189
end FranklRecovery.Features
