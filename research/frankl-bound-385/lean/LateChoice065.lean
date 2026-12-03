import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate065:LateChoice:=⟨7,[4,5,6]⟩
theorem candidateCheck065:candidate065.coarseCheck 65=true:=by decide +kernel
#print axioms candidateCheck065
end FranklRecovery.Features
