import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate067:LateChoice:=⟨7,[4,5,6]⟩
theorem candidateCheck067:candidate067.coarseCheck 67=true:=by decide +kernel
#print axioms candidateCheck067
end FranklRecovery.Features
