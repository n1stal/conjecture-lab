import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate159:LateChoice:=⟨26,[27]⟩
theorem candidateCheck159:candidate159.coarseCheck 159=true:=by decide +kernel
#print axioms candidateCheck159
end FranklRecovery.Features
