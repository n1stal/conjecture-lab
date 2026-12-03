import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate142:LateChoice:=⟨26,[24,25]⟩
theorem candidateCheck142:candidate142.coarseCheck 142=true:=by decide +kernel
#print axioms candidateCheck142
end FranklRecovery.Features
