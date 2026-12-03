import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags191:Flags:=⟨.down,.unknown⟩
theorem monoFlagsCheck191:MonoRange.coarseCheck 191 monoFlags191=true:=by decide +kernel
#print axioms monoFlagsCheck191
end FranklRecovery.Features
