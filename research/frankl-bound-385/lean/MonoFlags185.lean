import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags185:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck185:MonoRange.coarseCheck 185 monoFlags185=true:=by decide +kernel
#print axioms monoFlagsCheck185
end FranklRecovery.Features
