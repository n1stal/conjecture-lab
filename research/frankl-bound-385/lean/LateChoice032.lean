import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate032:LateChoice:=⟨1,[2]⟩
theorem candidateCheck032:candidate032.coarseCheck 32=true:=by decide +kernel
#print axioms candidateCheck032
end FranklRecovery.Features
