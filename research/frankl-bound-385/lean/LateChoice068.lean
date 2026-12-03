import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate068:LateChoice:=⟨7,[4,5,6]⟩
theorem candidateCheck068:candidate068.coarseCheck 68=true:=by decide +kernel
#print axioms candidateCheck068
end FranklRecovery.Features
