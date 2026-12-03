import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate029:LateChoice:=⟨1,[2]⟩
theorem candidateCheck029:candidate029.coarseCheck 29=true:=by decide +kernel
#print axioms candidateCheck029
end FranklRecovery.Features
