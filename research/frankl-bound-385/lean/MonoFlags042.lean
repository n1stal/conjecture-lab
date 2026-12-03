import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags042:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck042:MonoRange.coarseCheck 42 monoFlags042=true:=by decide +kernel
#print axioms monoFlagsCheck042
end FranklRecovery.Features
