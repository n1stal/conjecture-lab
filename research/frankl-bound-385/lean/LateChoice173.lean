import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate173:LateChoice:=⟨31,[29,30]⟩
theorem candidateCheck173:candidate173.coarseCheck 173=true:=by decide +kernel
#print axioms candidateCheck173
end FranklRecovery.Features
