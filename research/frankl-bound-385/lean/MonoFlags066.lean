import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags066:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck066:MonoRange.coarseCheck 66 monoFlags066=true:=by decide +kernel
#print axioms monoFlagsCheck066
end FranklRecovery.Features
