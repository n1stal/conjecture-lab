import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags064:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck064:MonoRange.coarseCheck 64 monoFlags064=true:=by decide +kernel
#print axioms monoFlagsCheck064
end FranklRecovery.Features
