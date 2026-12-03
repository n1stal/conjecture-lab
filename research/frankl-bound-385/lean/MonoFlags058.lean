import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags058:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck058:MonoRange.coarseCheck 58 monoFlags058=true:=by decide +kernel
#print axioms monoFlagsCheck058
end FranklRecovery.Features
