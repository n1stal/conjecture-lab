import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate080:LateChoice:=⟨8,[6,7]⟩
theorem candidateCheck080:candidate080.coarseCheck 80=true:=by decide +kernel
#print axioms candidateCheck080
end FranklRecovery.Features
