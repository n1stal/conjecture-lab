import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags123:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck123:MonoRange.coarseCheck 123 monoFlags123=true:=by decide +kernel
#print axioms monoFlagsCheck123
end FranklRecovery.Features
