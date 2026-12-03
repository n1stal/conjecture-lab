import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate169:LateChoice:=⟨30,[26,27,29,31]⟩
theorem candidateCheck169:candidate169.coarseCheck 169=true:=by decide +kernel
#print axioms candidateCheck169
end FranklRecovery.Features
