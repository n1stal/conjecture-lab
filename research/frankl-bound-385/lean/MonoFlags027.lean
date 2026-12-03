import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags027:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck027:MonoRange.coarseCheck 27 monoFlags027=true:=by decide +kernel
#print axioms monoFlagsCheck027
end FranklRecovery.Features
