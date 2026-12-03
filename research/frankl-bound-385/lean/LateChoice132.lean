import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate132:LateChoice:=⟨19,[20]⟩
theorem candidateCheck132:candidate132.coarseCheck 132=true:=by decide +kernel
#print axioms candidateCheck132
end FranklRecovery.Features
