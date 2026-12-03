import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate165:LateChoice:=⟨26,[27,29,30,31]⟩
theorem candidateCheck165:candidate165.coarseCheck 165=true:=by decide +kernel
#print axioms candidateCheck165
end FranklRecovery.Features
