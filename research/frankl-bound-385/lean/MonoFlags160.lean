import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags160:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck160:MonoRange.coarseCheck 160 monoFlags160=true:=by decide +kernel
#print axioms monoFlagsCheck160
end FranklRecovery.Features
