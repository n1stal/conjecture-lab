import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags086:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck086:MonoRange.coarseCheck 86 monoFlags086=true:=by decide +kernel
#print axioms monoFlagsCheck086
end FranklRecovery.Features
