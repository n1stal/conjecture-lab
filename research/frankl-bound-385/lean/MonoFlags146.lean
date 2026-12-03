import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags146:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck146:MonoRange.coarseCheck 146 monoFlags146=true:=by decide +kernel
#print axioms monoFlagsCheck146
end FranklRecovery.Features
