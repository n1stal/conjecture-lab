import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate162:LateChoice:=⟨26,[27]⟩
theorem candidateCheck162:candidate162.coarseCheck 162=true:=by decide +kernel
#print axioms candidateCheck162
end FranklRecovery.Features
