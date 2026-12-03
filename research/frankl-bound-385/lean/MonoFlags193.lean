import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags193:Flags:=⟨.down,.down⟩
theorem monoFlagsCheck193:MonoRange.coarseCheck 193 monoFlags193=true:=by decide +kernel
#print axioms monoFlagsCheck193
end FranklRecovery.Features
