import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate064:LateChoice:=⟨7,[4,5,6]⟩
theorem candidateCheck064:candidate064.coarseCheck 64=true:=by decide +kernel
#print axioms candidateCheck064
end FranklRecovery.Features
