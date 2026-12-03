import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags028:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck028:MonoRange.coarseCheck 28 monoFlags028=true:=by decide +kernel
#print axioms monoFlagsCheck028
end FranklRecovery.Features
