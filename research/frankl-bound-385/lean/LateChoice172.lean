import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate172:LateChoice:=⟨31,[29,30]⟩
theorem candidateCheck172:candidate172.coarseCheck 172=true:=by decide +kernel
#print axioms candidateCheck172
end FranklRecovery.Features
