import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate130:LateChoice:=⟨18,[19]⟩
theorem candidateCheck130:candidate130.coarseCheck 130=true:=by decide +kernel
#print axioms candidateCheck130
end FranklRecovery.Features
