import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate048:LateChoice:=⟨7,[2,3,4,5,6,9]⟩
theorem candidateCheck048:candidate048.coarseCheck 48=true:=by decide +kernel
#print axioms candidateCheck048
end FranklRecovery.Features
