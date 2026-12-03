import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate140:LateChoice:=⟨25,[22,23,24,26]⟩
theorem candidateCheck140:candidate140.coarseCheck 140=true:=by decide +kernel
#print axioms candidateCheck140
end FranklRecovery.Features
