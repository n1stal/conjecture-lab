import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate087:LateChoice:=⟨8,[]⟩
theorem candidateCheck087:candidate087.coarseCheck 87=true:=by decide +kernel
#print axioms candidateCheck087
end FranklRecovery.Features
