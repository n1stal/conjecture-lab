import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate191:LateChoice:=⟨34,[]⟩
theorem candidateCheck191:candidate191.coarseCheck 191=true:=by decide +kernel
#print axioms candidateCheck191
end FranklRecovery.Features
