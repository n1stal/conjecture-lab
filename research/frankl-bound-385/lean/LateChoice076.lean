import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate076:LateChoice:=⟨7,[5,6,8]⟩
theorem candidateCheck076:candidate076.coarseCheck 76=true:=by decide +kernel
#print axioms candidateCheck076
end FranklRecovery.Features
