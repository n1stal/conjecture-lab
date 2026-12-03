import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags085:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck085:MonoRange.coarseCheck 85 monoFlags085=true:=by decide +kernel
#print axioms monoFlagsCheck085
end FranklRecovery.Features
