import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate105:LateChoice:=⟨11,[8,10]⟩
theorem candidateCheck105:candidate105.coarseCheck 105=true:=by decide +kernel
#print axioms candidateCheck105
end FranklRecovery.Features
