import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags149:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck149:MonoRange.coarseCheck 149 monoFlags149=true:=by decide +kernel
#print axioms monoFlagsCheck149
end FranklRecovery.Features
