import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate181:LateChoice:=⟨31,[29,30]⟩
theorem candidateCheck181:candidate181.coarseCheck 181=true:=by decide +kernel
#print axioms candidateCheck181
end FranklRecovery.Features
