import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate042:LateChoice:=⟨9,[1,2,3,4,5,6,7]⟩
theorem candidateCheck042:candidate042.coarseCheck 42=true:=by decide +kernel
#print axioms candidateCheck042
end FranklRecovery.Features
