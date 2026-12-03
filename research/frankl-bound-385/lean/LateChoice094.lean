import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate094:LateChoice:=⟨8,[]⟩
theorem candidateCheck094:candidate094.coarseCheck 94=true:=by decide +kernel
#print axioms candidateCheck094
end FranklRecovery.Features
