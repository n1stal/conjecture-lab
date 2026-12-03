import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags045:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck045:MonoRange.coarseCheck 45 monoFlags045=true:=by decide +kernel
#print axioms monoFlagsCheck045
end FranklRecovery.Features
