import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate133:LateChoice:=⟨19,[20,21]⟩
theorem candidateCheck133:candidate133.coarseCheck 133=true:=by decide +kernel
#print axioms candidateCheck133
end FranklRecovery.Features
