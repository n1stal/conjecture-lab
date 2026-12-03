import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate007:LateChoice:=⟨0,[]⟩
theorem candidateCheck007:candidate007.coarseCheck 7=true:=by decide +kernel
#print axioms candidateCheck007
end FranklRecovery.Features
