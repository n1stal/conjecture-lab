import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate009:LateChoice:=⟨0,[]⟩
theorem candidateCheck009:candidate009.coarseCheck 9=true:=by decide +kernel
#print axioms candidateCheck009
end FranklRecovery.Features
