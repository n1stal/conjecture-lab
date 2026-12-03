import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate010:LateChoice:=⟨0,[9]⟩
theorem candidateCheck010:candidate010.coarseCheck 10=true:=by decide +kernel
#print axioms candidateCheck010
end FranklRecovery.Features
