import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate182:LateChoice:=⟨31,[29,30]⟩
theorem candidateCheck182:candidate182.coarseCheck 182=true:=by decide +kernel
#print axioms candidateCheck182
end FranklRecovery.Features
