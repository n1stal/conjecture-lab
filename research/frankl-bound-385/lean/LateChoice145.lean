import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate145:LateChoice:=⟨26,[25]⟩
theorem candidateCheck145:candidate145.coarseCheck 145=true:=by decide +kernel
#print axioms candidateCheck145
end FranklRecovery.Features
