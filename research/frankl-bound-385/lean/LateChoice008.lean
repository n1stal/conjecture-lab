import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate008:LateChoice:=⟨0,[]⟩
theorem candidateCheck008:candidate008.coarseCheck 8=true:=by decide +kernel
#print axioms candidateCheck008
end FranklRecovery.Features
