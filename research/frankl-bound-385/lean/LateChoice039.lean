import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate039:LateChoice:=⟨9,[1,2,3,7]⟩
theorem candidateCheck039:candidate039.coarseCheck 39=true:=by decide +kernel
#print axioms candidateCheck039
end FranklRecovery.Features
