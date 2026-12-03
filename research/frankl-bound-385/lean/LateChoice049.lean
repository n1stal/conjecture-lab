import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate049:LateChoice:=⟨7,[2,3,4,5,6,9]⟩
theorem candidateCheck049:candidate049.coarseCheck 49=true:=by decide +kernel
#print axioms candidateCheck049
end FranklRecovery.Features
