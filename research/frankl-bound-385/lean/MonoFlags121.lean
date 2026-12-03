import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags121:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck121:MonoRange.coarseCheck 121 monoFlags121=true:=by decide +kernel
#print axioms monoFlagsCheck121
end FranklRecovery.Features
