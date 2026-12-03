import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate092:LateChoice:=⟨8,[]⟩
theorem candidateCheck092:candidate092.coarseCheck 92=true:=by decide +kernel
#print axioms candidateCheck092
end FranklRecovery.Features
