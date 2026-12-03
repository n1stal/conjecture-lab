import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate141:LateChoice:=⟨26,[23,24,25]⟩
theorem candidateCheck141:candidate141.coarseCheck 141=true:=by decide +kernel
#print axioms candidateCheck141
end FranklRecovery.Features
