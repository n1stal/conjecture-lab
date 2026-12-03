import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags162:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck162:MonoRange.coarseCheck 162 monoFlags162=true:=by decide +kernel
#print axioms monoFlagsCheck162
end FranklRecovery.Features
