import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags053:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck053:MonoRange.coarseCheck 53 monoFlags053=true:=by decide +kernel
#print axioms monoFlagsCheck053
end FranklRecovery.Features
