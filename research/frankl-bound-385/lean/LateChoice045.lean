import RecoveredLateFilter
namespace FranklRecovery.Features
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidate045:LateChoice:=⟨7,[1,2,3,4,5,6,9]⟩
theorem candidateCheck045:candidate045.coarseCheck 45=true:=by decide +kernel
#print axioms candidateCheck045
end FranklRecovery.Features
