import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate085:LateChoice:=⟨8,[]⟩
theorem candidateCheck085:candidate085.coarseCheck 85=true:=by decide +kernel
#print axioms candidateCheck085
end FranklRecovery.Features
