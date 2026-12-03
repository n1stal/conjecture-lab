import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate126:LateChoice:=⟨18,[17]⟩
theorem candidateCheck126:candidate126.coarseCheck 126=true:=by decide +kernel
#print axioms candidateCheck126
end FranklRecovery.Features
