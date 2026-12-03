import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags110:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck110:MonoRange.coarseCheck 110 monoFlags110=true:=by decide +kernel
#print axioms monoFlagsCheck110
end FranklRecovery.Features
