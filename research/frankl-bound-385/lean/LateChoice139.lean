import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate139:LateChoice:=⟨24,[22,23,25,26]⟩
theorem candidateCheck139:candidate139.coarseCheck 139=true:=by decide +kernel
#print axioms candidateCheck139
end FranklRecovery.Features
