import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate125:LateChoice:=⟨17,[]⟩
theorem candidateCheck125:candidate125.coarseCheck 125=true:=by decide +kernel
#print axioms candidateCheck125
end FranklRecovery.Features
