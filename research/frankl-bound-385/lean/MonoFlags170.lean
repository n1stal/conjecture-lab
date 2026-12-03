import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags170:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck170:MonoRange.coarseCheck 170 monoFlags170=true:=by decide +kernel
#print axioms monoFlagsCheck170
end FranklRecovery.Features
