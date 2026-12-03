import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags177:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck177:MonoRange.coarseCheck 177 monoFlags177=true:=by decide +kernel
#print axioms monoFlagsCheck177
end FranklRecovery.Features
