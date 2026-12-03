import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate019:LateChoice:=⟨1,[9]⟩
theorem candidateCheck019:candidate019.coarseCheck 19=true:=by decide +kernel
#print axioms candidateCheck019
end FranklRecovery.Features
