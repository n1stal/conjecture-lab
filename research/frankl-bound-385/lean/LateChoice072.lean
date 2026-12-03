import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate072:LateChoice:=⟨7,[4,5,6,8]⟩
theorem candidateCheck072:candidate072.coarseCheck 72=true:=by decide +kernel
#print axioms candidateCheck072
end FranklRecovery.Features
