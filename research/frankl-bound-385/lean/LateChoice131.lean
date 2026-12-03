import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate131:LateChoice:=⟨19,[18,20]⟩
theorem candidateCheck131:candidate131.coarseCheck 131=true:=by decide +kernel
#print axioms candidateCheck131
end FranklRecovery.Features
