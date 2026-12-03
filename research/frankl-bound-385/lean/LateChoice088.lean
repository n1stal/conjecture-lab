import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate088:LateChoice:=⟨8,[]⟩
theorem candidateCheck088:candidate088.coarseCheck 88=true:=by decide +kernel
#print axioms candidateCheck088
end FranklRecovery.Features
