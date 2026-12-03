import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags068:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck068:MonoRange.coarseCheck 68 monoFlags068=true:=by decide +kernel
#print axioms monoFlagsCheck068
end FranklRecovery.Features
