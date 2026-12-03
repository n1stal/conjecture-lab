import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate035:LateChoice:=⟨1,[2,9]⟩
theorem candidateCheck035:candidate035.coarseCheck 35=true:=by decide +kernel
#print axioms candidateCheck035
end FranklRecovery.Features
