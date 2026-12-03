import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags024:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck024:MonoRange.coarseCheck 24 monoFlags024=true:=by decide +kernel
#print axioms monoFlagsCheck024
end FranklRecovery.Features
