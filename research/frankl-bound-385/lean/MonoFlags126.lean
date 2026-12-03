import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags126:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck126:MonoRange.coarseCheck 126 monoFlags126=true:=by decide +kernel
#print axioms monoFlagsCheck126
end FranklRecovery.Features
