import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate118:LateChoice:=⟨11,[13]⟩
theorem candidateCheck118:candidate118.coarseCheck 118=true:=by decide +kernel
#print axioms candidateCheck118
end FranklRecovery.Features
