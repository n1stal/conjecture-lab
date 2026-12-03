import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate190:LateChoice:=⟨34,[]⟩
theorem candidateCheck190:candidate190.coarseCheck 190=true:=by decide +kernel
#print axioms candidateCheck190
end FranklRecovery.Features
