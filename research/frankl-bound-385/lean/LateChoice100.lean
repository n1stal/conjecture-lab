import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate100:LateChoice:=⟨8,[]⟩
theorem candidateCheck100:candidate100.coarseCheck 100=true:=by decide +kernel
#print axioms candidateCheck100
end FranklRecovery.Features
