import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags156:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck156:MonoRange.coarseCheck 156 monoFlags156=true:=by decide +kernel
#print axioms monoFlagsCheck156
end FranklRecovery.Features
