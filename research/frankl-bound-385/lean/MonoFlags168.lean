import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags168:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck168:MonoRange.coarseCheck 168 monoFlags168=true:=by decide +kernel
#print axioms monoFlagsCheck168
end FranklRecovery.Features
