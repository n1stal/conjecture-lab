import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags033:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck033:MonoRange.coarseCheck 33 monoFlags033=true:=by decide +kernel
#print axioms monoFlagsCheck033
end FranklRecovery.Features
