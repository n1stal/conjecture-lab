import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags092:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck092:MonoRange.coarseCheck 92 monoFlags092=true:=by decide +kernel
#print axioms monoFlagsCheck092
end FranklRecovery.Features
