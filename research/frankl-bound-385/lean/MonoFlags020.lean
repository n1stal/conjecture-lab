import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags020:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck020:MonoRange.coarseCheck 20 monoFlags020=true:=by decide +kernel
#print axioms monoFlagsCheck020
end FranklRecovery.Features
