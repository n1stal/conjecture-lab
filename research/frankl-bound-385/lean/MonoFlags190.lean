import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags190:Flags:=⟨.down,.unknown⟩
theorem monoFlagsCheck190:MonoRange.coarseCheck 190 monoFlags190=true:=by decide +kernel
#print axioms monoFlagsCheck190
end FranklRecovery.Features
