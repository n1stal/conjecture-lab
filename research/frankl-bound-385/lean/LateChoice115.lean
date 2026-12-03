import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate115:LateChoice:=⟨11,[]⟩
theorem candidateCheck115:candidate115.coarseCheck 115=true:=by decide +kernel
#print axioms candidateCheck115
end FranklRecovery.Features
