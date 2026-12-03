import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate056:LateChoice:=⟨7,[3,4,5,6]⟩
theorem candidateCheck056:candidate056.coarseCheck 56=true:=by decide +kernel
#print axioms candidateCheck056
end FranklRecovery.Features
