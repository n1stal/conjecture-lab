import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate084:LateChoice:=⟨8,[]⟩
theorem candidateCheck084:candidate084.coarseCheck 84=true:=by decide +kernel
#print axioms candidateCheck084
end FranklRecovery.Features
