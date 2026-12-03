import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate018:LateChoice:=⟨1,[0,9]⟩
theorem candidateCheck018:candidate018.coarseCheck 18=true:=by decide +kernel
#print axioms candidateCheck018
end FranklRecovery.Features
