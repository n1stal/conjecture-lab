import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate127:LateChoice:=⟨18,[]⟩
theorem candidateCheck127:candidate127.coarseCheck 127=true:=by decide +kernel
#print axioms candidateCheck127
end FranklRecovery.Features
