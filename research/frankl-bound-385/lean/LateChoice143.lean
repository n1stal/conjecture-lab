import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate143:LateChoice:=⟨26,[24,25]⟩
theorem candidateCheck143:candidate143.coarseCheck 143=true:=by decide +kernel
#print axioms candidateCheck143
end FranklRecovery.Features
