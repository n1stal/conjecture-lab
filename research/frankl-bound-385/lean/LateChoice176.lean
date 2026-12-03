import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate176:LateChoice:=⟨31,[29,30]⟩
theorem candidateCheck176:candidate176.coarseCheck 176=true:=by decide +kernel
#print axioms candidateCheck176
end FranklRecovery.Features
