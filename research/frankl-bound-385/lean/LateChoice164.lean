import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate164:LateChoice:=⟨26,[27,29,30,31]⟩
theorem candidateCheck164:candidate164.coarseCheck 164=true:=by decide +kernel
#print axioms candidateCheck164
end FranklRecovery.Features
