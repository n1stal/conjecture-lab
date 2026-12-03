import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate198:LateChoice:=⟨37,[34,35]⟩
theorem candidateCheck198:candidate198.coarseCheck 198=true:=by decide +kernel
#print axioms candidateCheck198
end FranklRecovery.Features
