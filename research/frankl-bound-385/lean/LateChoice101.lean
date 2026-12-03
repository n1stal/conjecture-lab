import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate101:LateChoice:=⟨8,[]⟩
theorem candidateCheck101:candidate101.coarseCheck 101=true:=by decide +kernel
#print axioms candidateCheck101
end FranklRecovery.Features
