import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate122:LateChoice:=⟨17,[11,13,14,15,16]⟩
theorem candidateCheck122:candidate122.coarseCheck 122=true:=by decide +kernel
#print axioms candidateCheck122
end FranklRecovery.Features
