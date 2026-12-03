import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags059:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck059:MonoRange.coarseCheck 59 monoFlags059=true:=by decide +kernel
#print axioms monoFlagsCheck059
end FranklRecovery.Features
