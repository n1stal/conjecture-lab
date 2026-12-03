import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags182:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck182:MonoRange.coarseCheck 182 monoFlags182=true:=by decide +kernel
#print axioms monoFlagsCheck182
end FranklRecovery.Features
