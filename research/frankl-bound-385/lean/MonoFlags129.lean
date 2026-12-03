import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags129:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck129:MonoRange.coarseCheck 129 monoFlags129=true:=by decide +kernel
#print axioms monoFlagsCheck129
end FranklRecovery.Features
