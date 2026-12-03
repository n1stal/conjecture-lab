import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate027:LateChoice:=⟨1,[]⟩
theorem candidateCheck027:candidate027.coarseCheck 27=true:=by decide +kernel
#print axioms candidateCheck027
end FranklRecovery.Features
