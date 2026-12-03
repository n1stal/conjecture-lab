import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags178:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck178:MonoRange.coarseCheck 178 monoFlags178=true:=by decide +kernel
#print axioms monoFlagsCheck178
end FranklRecovery.Features
