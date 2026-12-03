import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate199:LateChoice:=⟨37,[34,35]⟩
theorem candidateCheck199:candidate199.coarseCheck 199=true:=by decide +kernel
#print axioms candidateCheck199
end FranklRecovery.Features
