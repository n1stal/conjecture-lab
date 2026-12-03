import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate137:LateChoice:=⟨22,[21,23,24,25,26]⟩
theorem candidateCheck137:candidate137.coarseCheck 137=true:=by decide +kernel
#print axioms candidateCheck137
end FranklRecovery.Features
