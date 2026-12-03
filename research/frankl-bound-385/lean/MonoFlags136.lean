import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags136:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck136:MonoRange.coarseCheck 136 monoFlags136=true:=by decide +kernel
#print axioms monoFlagsCheck136
end FranklRecovery.Features
