import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags023:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck023:MonoRange.coarseCheck 23 monoFlags023=true:=by decide +kernel
#print axioms monoFlagsCheck023
end FranklRecovery.Features
