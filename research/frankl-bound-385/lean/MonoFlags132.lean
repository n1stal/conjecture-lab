import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags132:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck132:MonoRange.coarseCheck 132 monoFlags132=true:=by decide +kernel
#print axioms monoFlagsCheck132
end FranklRecovery.Features
