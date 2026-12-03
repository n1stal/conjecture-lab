import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate170:LateChoice:=⟨31,[27,29,30]⟩
theorem candidateCheck170:candidate170.coarseCheck 170=true:=by decide +kernel
#print axioms candidateCheck170
end FranklRecovery.Features
