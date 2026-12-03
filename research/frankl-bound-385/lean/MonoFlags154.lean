import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags154:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck154:MonoRange.coarseCheck 154 monoFlags154=true:=by decide +kernel
#print axioms monoFlagsCheck154
end FranklRecovery.Features
