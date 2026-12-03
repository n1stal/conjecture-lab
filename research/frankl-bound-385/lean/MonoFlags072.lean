import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags072:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck072:MonoRange.coarseCheck 72 monoFlags072=true:=by decide +kernel
#print axioms monoFlagsCheck072
end FranklRecovery.Features
