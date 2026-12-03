import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags173:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck173:MonoRange.coarseCheck 173 monoFlags173=true:=by decide +kernel
#print axioms monoFlagsCheck173
end FranklRecovery.Features
