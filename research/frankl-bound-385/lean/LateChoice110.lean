import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate110:LateChoice:=⟨11,[10]⟩
theorem candidateCheck110:candidate110.coarseCheck 110=true:=by decide +kernel
#print axioms candidateCheck110
end FranklRecovery.Features
