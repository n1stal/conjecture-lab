import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate014:LateChoice:=⟨9,[0,1]⟩
theorem candidateCheck014:candidate014.coarseCheck 14=true:=by decide +kernel
#print axioms candidateCheck014
end FranklRecovery.Features
