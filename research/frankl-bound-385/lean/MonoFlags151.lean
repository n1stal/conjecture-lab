import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags151:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck151:MonoRange.coarseCheck 151 monoFlags151=true:=by decide +kernel
#print axioms monoFlagsCheck151
end FranklRecovery.Features
