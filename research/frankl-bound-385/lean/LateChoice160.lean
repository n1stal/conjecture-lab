import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate160:LateChoice:=⟨26,[27]⟩
theorem candidateCheck160:candidate160.coarseCheck 160=true:=by decide +kernel
#print axioms candidateCheck160
end FranklRecovery.Features
