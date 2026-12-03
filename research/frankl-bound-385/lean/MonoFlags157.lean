import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags157:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck157:MonoRange.coarseCheck 157 monoFlags157=true:=by decide +kernel
#print axioms monoFlagsCheck157
end FranklRecovery.Features
