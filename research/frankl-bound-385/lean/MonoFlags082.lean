import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags082:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck082:MonoRange.coarseCheck 82 monoFlags082=true:=by decide +kernel
#print axioms monoFlagsCheck082
end FranklRecovery.Features
