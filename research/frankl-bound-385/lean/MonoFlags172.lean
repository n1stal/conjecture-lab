import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags172:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck172:MonoRange.coarseCheck 172 monoFlags172=true:=by decide +kernel
#print axioms monoFlagsCheck172
end FranklRecovery.Features
