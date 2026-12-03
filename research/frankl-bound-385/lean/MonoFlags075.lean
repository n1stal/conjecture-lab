import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags075:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck075:MonoRange.coarseCheck 75 monoFlags075=true:=by decide +kernel
#print axioms monoFlagsCheck075
end FranklRecovery.Features
