import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate121:LateChoice:=⟨13,[11,14,15]⟩
theorem candidateCheck121:candidate121.coarseCheck 121=true:=by decide +kernel
#print axioms candidateCheck121
end FranklRecovery.Features
