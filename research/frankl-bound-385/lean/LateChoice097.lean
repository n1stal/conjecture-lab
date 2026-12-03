import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate097:LateChoice:=⟨8,[]⟩
theorem candidateCheck097:candidate097.coarseCheck 97=true:=by decide +kernel
#print axioms candidateCheck097
end FranklRecovery.Features
