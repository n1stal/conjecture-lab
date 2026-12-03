import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate167:LateChoice:=⟨29,[26,27,30,31]⟩
theorem candidateCheck167:candidate167.coarseCheck 167=true:=by decide +kernel
#print axioms candidateCheck167
end FranklRecovery.Features
