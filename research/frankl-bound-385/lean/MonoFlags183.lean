import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags183:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck183:MonoRange.coarseCheck 183 monoFlags183=true:=by decide +kernel
#print axioms monoFlagsCheck183
end FranklRecovery.Features
