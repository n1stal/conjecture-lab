import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags196:Flags:=⟨.down,.down⟩
theorem monoFlagsCheck196:MonoRange.coarseCheck 196 monoFlags196=true:=by decide +kernel
#print axioms monoFlagsCheck196
end FranklRecovery.Features
