import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate186:LateChoice:=⟨31,[29,30,34]⟩
theorem candidateCheck186:candidate186.coarseCheck 186=true:=by decide +kernel
#print axioms candidateCheck186
end FranklRecovery.Features
