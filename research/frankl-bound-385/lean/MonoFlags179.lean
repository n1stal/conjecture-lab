import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags179:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck179:MonoRange.coarseCheck 179 monoFlags179=true:=by decide +kernel
#print axioms monoFlagsCheck179
end FranklRecovery.Features
