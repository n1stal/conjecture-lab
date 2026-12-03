import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate022:LateChoice:=⟨1,[]⟩
theorem candidateCheck022:candidate022.coarseCheck 22=true:=by decide +kernel
#print axioms candidateCheck022
end FranklRecovery.Features
