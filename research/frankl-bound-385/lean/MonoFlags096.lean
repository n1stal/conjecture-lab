import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags096:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck096:MonoRange.coarseCheck 96 monoFlags096=true:=by decide +kernel
#print axioms monoFlagsCheck096
end FranklRecovery.Features
