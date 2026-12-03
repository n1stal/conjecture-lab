import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags142:Flags:=⟨.down,.unknown⟩
theorem monoFlagsCheck142:MonoRange.coarseCheck 142 monoFlags142=true:=by decide +kernel
#print axioms monoFlagsCheck142
end FranklRecovery.Features
