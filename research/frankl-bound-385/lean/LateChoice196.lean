import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate196:LateChoice:=⟨34,[35,37]⟩
theorem candidateCheck196:candidate196.coarseCheck 196=true:=by decide +kernel
#print axioms candidateCheck196
end FranklRecovery.Features
