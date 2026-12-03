import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate013:LateChoice:=⟨9,[0,1]⟩
theorem candidateCheck013:candidate013.coarseCheck 13=true:=by decide +kernel
#print axioms candidateCheck013
end FranklRecovery.Features
