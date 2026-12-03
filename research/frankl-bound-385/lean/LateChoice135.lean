import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate135:LateChoice:=⟨20,[21,22,23]⟩
theorem candidateCheck135:candidate135.coarseCheck 135=true:=by decide +kernel
#print axioms candidateCheck135
end FranklRecovery.Features
