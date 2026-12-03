import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags046:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck046:MonoRange.coarseCheck 46 monoFlags046=true:=by decide +kernel
#print axioms monoFlagsCheck046
end FranklRecovery.Features
