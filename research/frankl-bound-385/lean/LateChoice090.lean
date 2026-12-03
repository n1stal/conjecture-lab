import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate090:LateChoice:=⟨8,[]⟩
theorem candidateCheck090:candidate090.coarseCheck 90=true:=by decide +kernel
#print axioms candidateCheck090
end FranklRecovery.Features
