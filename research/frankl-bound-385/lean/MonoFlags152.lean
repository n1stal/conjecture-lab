import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags152:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck152:MonoRange.coarseCheck 152 monoFlags152=true:=by decide +kernel
#print axioms monoFlagsCheck152
end FranklRecovery.Features
