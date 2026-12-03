import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate050:LateChoice:=⟨7,[2,3,4,5,6,9]⟩
theorem candidateCheck050:candidate050.coarseCheck 50=true:=by decide +kernel
#print axioms candidateCheck050
end FranklRecovery.Features
