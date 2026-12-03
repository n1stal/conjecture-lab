import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate071:LateChoice:=⟨7,[4,5,6,8]⟩
theorem candidateCheck071:candidate071.coarseCheck 71=true:=by decide +kernel
#print axioms candidateCheck071
end FranklRecovery.Features
