import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags163:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck163:MonoRange.coarseCheck 163 monoFlags163=true:=by decide +kernel
#print axioms monoFlagsCheck163
end FranklRecovery.Features
