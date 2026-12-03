import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate148:LateChoice:=⟨26,[25]⟩
theorem candidateCheck148:candidate148.coarseCheck 148=true:=by decide +kernel
#print axioms candidateCheck148
end FranklRecovery.Features
