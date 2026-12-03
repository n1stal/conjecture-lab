import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags159:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck159:MonoRange.coarseCheck 159 monoFlags159=true:=by decide +kernel
#print axioms monoFlagsCheck159
end FranklRecovery.Features
