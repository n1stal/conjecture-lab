import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags100:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck100:MonoRange.coarseCheck 100 monoFlags100=true:=by decide +kernel
#print axioms monoFlagsCheck100
end FranklRecovery.Features
