import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags187:Flags:=⟨.down,.unknown⟩
theorem monoFlagsCheck187:MonoRange.coarseCheck 187 monoFlags187=true:=by decide +kernel
#print axioms monoFlagsCheck187
end FranklRecovery.Features
