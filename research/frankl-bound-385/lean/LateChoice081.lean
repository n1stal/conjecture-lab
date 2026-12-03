import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate081:LateChoice:=⟨8,[6,7]⟩
theorem candidateCheck081:candidate081.coarseCheck 81=true:=by decide +kernel
#print axioms candidateCheck081
end FranklRecovery.Features
