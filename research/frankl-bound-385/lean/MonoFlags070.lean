import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags070:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck070:MonoRange.coarseCheck 70 monoFlags070=true:=by decide +kernel
#print axioms monoFlagsCheck070
end FranklRecovery.Features
