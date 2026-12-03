import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate053:LateChoice:=⟨7,[3,4,5,6]⟩
theorem candidateCheck053:candidate053.coarseCheck 53=true:=by decide +kernel
#print axioms candidateCheck053
end FranklRecovery.Features
