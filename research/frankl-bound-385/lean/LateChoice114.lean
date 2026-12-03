import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate114:LateChoice:=⟨11,[]⟩
theorem candidateCheck114:candidate114.coarseCheck 114=true:=by decide +kernel
#print axioms candidateCheck114
end FranklRecovery.Features
