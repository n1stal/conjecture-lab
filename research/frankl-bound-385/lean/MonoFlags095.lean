import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags095:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck095:MonoRange.coarseCheck 95 monoFlags095=true:=by decide +kernel
#print axioms monoFlagsCheck095
end FranklRecovery.Features
