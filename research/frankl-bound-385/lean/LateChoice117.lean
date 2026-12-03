import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate117:LateChoice:=⟨11,[]⟩
theorem candidateCheck117:candidate117.coarseCheck 117=true:=by decide +kernel
#print axioms candidateCheck117
end FranklRecovery.Features
