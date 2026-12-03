import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags105:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck105:MonoRange.coarseCheck 105 monoFlags105=true:=by decide +kernel
#print axioms monoFlagsCheck105
end FranklRecovery.Features
