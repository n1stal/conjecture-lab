import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags074:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck074:MonoRange.coarseCheck 74 monoFlags074=true:=by decide +kernel
#print axioms monoFlagsCheck074
end FranklRecovery.Features
