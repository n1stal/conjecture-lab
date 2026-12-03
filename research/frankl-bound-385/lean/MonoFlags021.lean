import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags021:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck021:MonoRange.coarseCheck 21 monoFlags021=true:=by decide +kernel
#print axioms monoFlagsCheck021
end FranklRecovery.Features
