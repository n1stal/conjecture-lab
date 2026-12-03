import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate091:LateChoice:=⟨8,[]⟩
theorem candidateCheck091:candidate091.coarseCheck 91=true:=by decide +kernel
#print axioms candidateCheck091
end FranklRecovery.Features
