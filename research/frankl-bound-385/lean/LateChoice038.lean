import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate038:LateChoice:=⟨1,[2,3,7,9]⟩
theorem candidateCheck038:candidate038.coarseCheck 38=true:=by decide +kernel
#print axioms candidateCheck038
end FranklRecovery.Features
