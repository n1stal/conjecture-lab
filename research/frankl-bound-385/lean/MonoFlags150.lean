import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags150:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck150:MonoRange.coarseCheck 150 monoFlags150=true:=by decide +kernel
#print axioms monoFlagsCheck150
end FranklRecovery.Features
