import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate119:LateChoice:=⟨11,[13,14]⟩
theorem candidateCheck119:candidate119.coarseCheck 119=true:=by decide +kernel
#print axioms candidateCheck119
end FranklRecovery.Features
