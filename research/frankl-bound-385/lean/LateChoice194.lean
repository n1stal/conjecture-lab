import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate194:LateChoice:=⟨34,[35]⟩
theorem candidateCheck194:candidate194.coarseCheck 194=true:=by decide +kernel
#print axioms candidateCheck194
end FranklRecovery.Features
