import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate012:LateChoice:=⟨0,[1,9]⟩
theorem candidateCheck012:candidate012.coarseCheck 12=true:=by decide +kernel
#print axioms candidateCheck012
end FranklRecovery.Features
