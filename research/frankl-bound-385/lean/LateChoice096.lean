import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate096:LateChoice:=⟨8,[]⟩
theorem candidateCheck096:candidate096.coarseCheck 96=true:=by decide +kernel
#print axioms candidateCheck096
end FranklRecovery.Features
