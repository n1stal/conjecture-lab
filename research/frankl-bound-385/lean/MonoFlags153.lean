import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags153:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck153:MonoRange.coarseCheck 153 monoFlags153=true:=by decide +kernel
#print axioms monoFlagsCheck153
end FranklRecovery.Features
