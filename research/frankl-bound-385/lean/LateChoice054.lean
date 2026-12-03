import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate054:LateChoice:=⟨7,[3,4,5,6]⟩
theorem candidateCheck054:candidate054.coarseCheck 54=true:=by decide +kernel
#print axioms candidateCheck054
end FranklRecovery.Features
