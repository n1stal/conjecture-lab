import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate026:LateChoice:=⟨1,[]⟩
theorem candidateCheck026:candidate026.coarseCheck 26=true:=by decide +kernel
#print axioms candidateCheck026
end FranklRecovery.Features
