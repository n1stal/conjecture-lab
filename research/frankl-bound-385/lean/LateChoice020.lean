import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate020:LateChoice:=⟨1,[9]⟩
theorem candidateCheck020:candidate020.coarseCheck 20=true:=by decide +kernel
#print axioms candidateCheck020
end FranklRecovery.Features
