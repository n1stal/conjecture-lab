import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags148:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck148:MonoRange.coarseCheck 148 monoFlags148=true:=by decide +kernel
#print axioms monoFlagsCheck148
end FranklRecovery.Features
