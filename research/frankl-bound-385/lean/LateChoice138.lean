import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate138:LateChoice:=⟨23,[21,22,24,25,26]⟩
theorem candidateCheck138:candidate138.coarseCheck 138=true:=by decide +kernel
#print axioms candidateCheck138
end FranklRecovery.Features
