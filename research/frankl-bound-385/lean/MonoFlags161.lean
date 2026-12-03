import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags161:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck161:MonoRange.coarseCheck 161 monoFlags161=true:=by decide +kernel
#print axioms monoFlagsCheck161
end FranklRecovery.Features
