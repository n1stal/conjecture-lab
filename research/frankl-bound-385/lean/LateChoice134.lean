import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate134:LateChoice:=⟨20,[19,21,22]⟩
theorem candidateCheck134:candidate134.coarseCheck 134=true:=by decide +kernel
#print axioms candidateCheck134
end FranklRecovery.Features
