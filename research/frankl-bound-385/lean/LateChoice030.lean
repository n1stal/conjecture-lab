import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate030:LateChoice:=⟨1,[2]⟩
theorem candidateCheck030:candidate030.coarseCheck 30=true:=by decide +kernel
#print axioms candidateCheck030
end FranklRecovery.Features
