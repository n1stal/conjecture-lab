import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags040:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck040:MonoRange.coarseCheck 40 monoFlags040=true:=by decide +kernel
#print axioms monoFlagsCheck040
end FranklRecovery.Features
