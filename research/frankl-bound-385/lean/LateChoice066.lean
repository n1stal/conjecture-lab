import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate066:LateChoice:=⟨7,[4,5,6]⟩
theorem candidateCheck066:candidate066.coarseCheck 66=true:=by decide +kernel
#print axioms candidateCheck066
end FranklRecovery.Features
