import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags098:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck098:MonoRange.coarseCheck 98 monoFlags098=true:=by decide +kernel
#print axioms monoFlagsCheck098
end FranklRecovery.Features
