import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate021:LateChoice:=⟨1,[9]⟩
theorem candidateCheck021:candidate021.coarseCheck 21=true:=by decide +kernel
#print axioms candidateCheck021
end FranklRecovery.Features
