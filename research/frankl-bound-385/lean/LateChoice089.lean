import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate089:LateChoice:=⟨8,[]⟩
theorem candidateCheck089:candidate089.coarseCheck 89=true:=by decide +kernel
#print axioms candidateCheck089
end FranklRecovery.Features
