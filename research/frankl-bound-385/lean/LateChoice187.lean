import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate187:LateChoice:=⟨31,[29,30,34]⟩
theorem candidateCheck187:candidate187.coarseCheck 187=true:=by decide +kernel
#print axioms candidateCheck187
end FranklRecovery.Features
