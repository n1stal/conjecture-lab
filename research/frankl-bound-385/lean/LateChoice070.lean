import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate070:LateChoice:=⟨7,[4,5,6,8]⟩
theorem candidateCheck070:candidate070.coarseCheck 70=true:=by decide +kernel
#print axioms candidateCheck070
end FranklRecovery.Features
