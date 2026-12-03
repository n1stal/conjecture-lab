import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate166:LateChoice:=⟨26,[27,29,30,31]⟩
theorem candidateCheck166:candidate166.coarseCheck 166=true:=by decide +kernel
#print axioms candidateCheck166
end FranklRecovery.Features
