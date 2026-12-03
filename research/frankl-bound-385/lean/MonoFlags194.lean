import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags194:Flags:=⟨.down,.down⟩
theorem monoFlagsCheck194:MonoRange.coarseCheck 194 monoFlags194=true:=by decide +kernel
#print axioms monoFlagsCheck194
end FranklRecovery.Features
