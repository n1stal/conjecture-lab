import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags084:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck084:MonoRange.coarseCheck 84 monoFlags084=true:=by decide +kernel
#print axioms monoFlagsCheck084
end FranklRecovery.Features
