import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags180:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck180:MonoRange.coarseCheck 180 monoFlags180=true:=by decide +kernel
#print axioms monoFlagsCheck180
end FranklRecovery.Features
