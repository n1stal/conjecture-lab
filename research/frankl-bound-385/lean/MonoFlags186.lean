import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags186:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck186:MonoRange.coarseCheck 186 monoFlags186=true:=by decide +kernel
#print axioms monoFlagsCheck186
end FranklRecovery.Features
