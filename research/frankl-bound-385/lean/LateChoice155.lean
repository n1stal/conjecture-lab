import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate155:LateChoice:=⟨26,[25,27]⟩
theorem candidateCheck155:candidate155.coarseCheck 155=true:=by decide +kernel
#print axioms candidateCheck155
end FranklRecovery.Features
