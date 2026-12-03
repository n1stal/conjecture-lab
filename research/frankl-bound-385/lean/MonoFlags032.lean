import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags032:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck032:MonoRange.coarseCheck 32 monoFlags032=true:=by decide +kernel
#print axioms monoFlagsCheck032
end FranklRecovery.Features
