import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags115:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck115:MonoRange.coarseCheck 115 monoFlags115=true:=by decide +kernel
#print axioms monoFlagsCheck115
end FranklRecovery.Features
