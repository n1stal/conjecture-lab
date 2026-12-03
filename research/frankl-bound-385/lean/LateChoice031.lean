import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate031:LateChoice:=⟨1,[2]⟩
theorem candidateCheck031:candidate031.coarseCheck 31=true:=by decide +kernel
#print axioms candidateCheck031
end FranklRecovery.Features
