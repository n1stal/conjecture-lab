import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate163:LateChoice:=⟨26,[27,29,30]⟩
theorem candidateCheck163:candidate163.coarseCheck 163=true:=by decide +kernel
#print axioms candidateCheck163
end FranklRecovery.Features
