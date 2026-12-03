import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags049:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck049:MonoRange.coarseCheck 49 monoFlags049=true:=by decide +kernel
#print axioms monoFlagsCheck049
end FranklRecovery.Features
