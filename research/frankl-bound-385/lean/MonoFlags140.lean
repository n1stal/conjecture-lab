import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags140:Flags:=⟨.down,.unknown⟩
theorem monoFlagsCheck140:MonoRange.coarseCheck 140 monoFlags140=true:=by decide +kernel
#print axioms monoFlagsCheck140
end FranklRecovery.Features
