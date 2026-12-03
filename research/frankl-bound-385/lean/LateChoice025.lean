import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate025:LateChoice:=⟨1,[]⟩
theorem candidateCheck025:candidate025.coarseCheck 25=true:=by decide +kernel
#print axioms candidateCheck025
end FranklRecovery.Features
