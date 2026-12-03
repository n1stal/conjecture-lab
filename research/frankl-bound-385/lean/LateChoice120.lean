import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate120:LateChoice:=⟨13,[11,14]⟩
theorem candidateCheck120:candidate120.coarseCheck 120=true:=by decide +kernel
#print axioms candidateCheck120
end FranklRecovery.Features
