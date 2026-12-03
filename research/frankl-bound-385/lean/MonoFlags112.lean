import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags112:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck112:MonoRange.coarseCheck 112 monoFlags112=true:=by decide +kernel
#print axioms monoFlagsCheck112
end FranklRecovery.Features
