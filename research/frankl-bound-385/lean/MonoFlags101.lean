import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags101:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck101:MonoRange.coarseCheck 101 monoFlags101=true:=by decide +kernel
#print axioms monoFlagsCheck101
end FranklRecovery.Features
