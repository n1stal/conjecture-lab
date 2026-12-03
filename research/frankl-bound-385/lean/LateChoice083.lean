import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate083:LateChoice:=⟨8,[7]⟩
theorem candidateCheck083:candidate083.coarseCheck 83=true:=by decide +kernel
#print axioms candidateCheck083
end FranklRecovery.Features
