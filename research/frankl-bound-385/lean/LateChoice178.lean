import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate178:LateChoice:=⟨31,[29,30]⟩
theorem candidateCheck178:candidate178.coarseCheck 178=true:=by decide +kernel
#print axioms candidateCheck178
end FranklRecovery.Features
