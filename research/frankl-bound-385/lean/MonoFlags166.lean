import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags166:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck166:MonoRange.coarseCheck 166 monoFlags166=true:=by decide +kernel
#print axioms monoFlagsCheck166
end FranklRecovery.Features
