import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags025:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck025:MonoRange.coarseCheck 25 monoFlags025=true:=by decide +kernel
#print axioms monoFlagsCheck025
end FranklRecovery.Features
