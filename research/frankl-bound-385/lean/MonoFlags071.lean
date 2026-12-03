import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags071:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck071:MonoRange.coarseCheck 71 monoFlags071=true:=by decide +kernel
#print axioms monoFlagsCheck071
end FranklRecovery.Features
