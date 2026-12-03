import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate183:LateChoice:=⟨31,[29,30]⟩
theorem candidateCheck183:candidate183.coarseCheck 183=true:=by decide +kernel
#print axioms candidateCheck183
end FranklRecovery.Features
