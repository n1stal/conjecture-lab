import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags081:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck081:MonoRange.coarseCheck 81 monoFlags081=true:=by decide +kernel
#print axioms monoFlagsCheck081
end FranklRecovery.Features
