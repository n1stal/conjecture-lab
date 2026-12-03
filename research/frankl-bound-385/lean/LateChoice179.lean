import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate179:LateChoice:=⟨31,[29,30]⟩
theorem candidateCheck179:candidate179.coarseCheck 179=true:=by decide +kernel
#print axioms candidateCheck179
end FranklRecovery.Features
