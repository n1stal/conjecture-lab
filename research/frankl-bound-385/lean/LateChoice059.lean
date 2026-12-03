import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate059:LateChoice:=⟨7,[3,4,5,6]⟩
theorem candidateCheck059:candidate059.coarseCheck 59=true:=by decide +kernel
#print axioms candidateCheck059
end FranklRecovery.Features
