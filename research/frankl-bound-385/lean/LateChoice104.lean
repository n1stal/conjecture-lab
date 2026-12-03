import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate104:LateChoice:=⟨11,[8,10]⟩
theorem candidateCheck104:candidate104.coarseCheck 104=true:=by decide +kernel
#print axioms candidateCheck104
end FranklRecovery.Features
