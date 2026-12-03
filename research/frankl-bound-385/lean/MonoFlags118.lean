import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags118:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck118:MonoRange.coarseCheck 118 monoFlags118=true:=by decide +kernel
#print axioms monoFlagsCheck118
end FranklRecovery.Features
